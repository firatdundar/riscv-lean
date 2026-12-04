import RISCV.UserSail.Core

/-!
# Refinement against Sail: fences, `ecall`, `ebreak`

* `fence` (any `fm`/`pred`/`succ`/`rs1`/`rd` fields), `fence.tso` and `fence.i` are no-ops in Sail's
  sequential model in machine mode (`is_fiom_active` is false in M-mode and `sail_barrier` is
  `pure ()`), matching the user model's `pure (s.next len)`.
* `ecall`/`ebreak` stop the user model with `.ecall`/`.ebreak`. Sail's `execute` does not change
  the state and returns the corresponding `Trap` (machine-mode environment call / software
  breakpoint at `PC`); the trap handler (`mepc`, `mcause`, jump to `mtvec`) runs afterwards in
  `try_step`, which is where the two models stop corresponding.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

theorem fiom_inactive {σ : SState} (he : Env σ) : is_fiom_active () σ = .ok false σ := by
  simp [is_fiom_active, bind, EStateM.bind, readReg_of_get he.priv, pure, EStateM.pure]

/-- A Sail instruction whose execution does nothing but retire. -/
def NopStep (ins : instruction) : Prop := ∀ σ, Env σ → execute ins σ = .ok RETIRE_SUCCESS σ

theorem NopStep.spec {ins : instruction} (h : NopStep ins) (len : Int) :
    ExecSpec ins len (fun _ => True) id (fun _ => none) := by
  intro s σ _ hR he hn
  exact ⟨σ, h σ he, hR, fun _ _ _ _ => rfl, rfl, hn⟩

theorem fence_nop (fm pred succ : BitVec 4) (rs rd : regidx) :
    NopStep (instruction.FENCE (fm, pred, succ, rs, rd)) := by
  intro σ he
  delta execute; dsimp only
  simp only [execute_FENCE, bind, EStateM.bind, fiom_inactive he]
  generalize (Sail.BitVec.extractLsb (effective_fence_set pred false) 1 0,
    Sail.BitVec.extractLsb (effective_fence_set succ false) 1 0) = p
  split <;> simp [LeanRV64D.ConcurrencyInterfaceV1.sail_barrier, PreSail.sail_barrier,
    EStateM.bind, pure, EStateM.pure, RETIRE_SUCCESS]

theorem fence_tso_nop : NopStep (instruction.FENCE_TSO ()) := by
  intro σ _
  delta execute; dsimp only
  simp [execute_FENCE_TSO, bind, EStateM.bind, LeanRV64D.ConcurrencyInterfaceV1.sail_barrier, PreSail.sail_barrier, pure, EStateM.pure, RETIRE_SUCCESS]

theorem fencei_nop (imm : BitVec 12) (rs rd : regidx) :
    NopStep (instruction.FENCEI (imm, rs, rd)) := by
  intro σ _
  delta execute; dsimp only
  simp [execute_FENCEI, bind, EStateM.bind, LeanRV64D.ConcurrencyInterfaceV1.sail_barrier, PreSail.sail_barrier, pure, EStateM.pure, RETIRE_SUCCESS]

/-- The user model's `fence`/`fence.i` step is refined by any Sail no-op instruction (any `FENCE`
encoding, `FENCE_TSO`, `FENCEI`). -/
theorem exec_refines_nop {i : Instr} (hi : i = .fence ∨ i = .fencei) {ins : instruction}
    (hn : NopStep ins) (len : Int) {s s' : State} {σ : SState} (h : R s σ) (he : Env σ)
    (hs : exec i (BitVec.ofInt 64 len) s = .ok s') :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ Env σ' ∧ σ'.mem = σ.mem ∧
      s'.mem = s.mem ∧ SameCfg σ σ' ∧ sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  have hs' : s' = s.next (BitVec.ofInt 64 len) := by
    rcases hi with rfl | rfl <;>
      simpa [exec, pure, Except.pure] using hs.symm
  subst hs'
  obtain ⟨σ', hx, hR, hE, hm, hc, h1⟩ := sailExecute_spec (hn.spec len) (s := s) trivial h he
  exact ⟨σ', hx, hR, hE, hm, rfl, hc, h1⟩

theorem exec_ecall (s : State) (len : BitVec 64) : exec .ecall len s = .error .ecall := rfl
theorem exec_ebreak (s : State) (len : BitVec 64) : exec .ebreak len s = .error .ebreak := rfl

/-- `ecall` in machine mode: Sail's execute phase leaves the state untouched and reports a
machine-mode environment-call trap at the current `PC`. -/
theorem execute_ecall {s : State} {σ : SState} (h : R s σ) (he : Env σ) :
    execute (instruction.ECALL ()) σ =
      .ok (ExecutionResult.Trap (Privilege.Machine,
        { trap := ExceptionType.E_M_EnvCall (), excinfo := none, ext := none }, s.pc)) σ := by
  delta execute; dsimp only
  simp [execute_ECALL, trap, bind, EStateM.bind, readReg_of_get he.priv, readReg_of_get h.pc,
    pure, EStateM.pure]

/-- `ebreak`: Sail reports a software-breakpoint trap at the current `PC`, state untouched. -/
theorem execute_ebreak {s : State} {σ : SState} (h : R s σ) (he : Env σ) :
    execute (instruction.EBREAK ()) σ =
      .ok (ExecutionResult.Trap (Privilege.Machine,
        make_sync_exception (ExceptionType.E_Breakpoint breakpoint_cause.Brk_Software) s.pc, s.pc)) σ := by
  delta execute; dsimp only
  simp [execute_EBREAK, trap, bind, EStateM.bind, readReg_of_get he.priv, readReg_of_get h.pc,
    pure, EStateM.pure]

/-! ## Compressed instructions

Sail executes every RVC instruction by `ExecuteAs` of its 32-bit expansion, which `sailExecute`
re-runs once. So a compressed instruction refines the user step exactly when its expansion does. -/

/-- `c` is executed as `b`, without touching the state. -/
def ExpandsTo (c b : instruction) : Prop := ∀ σ : SState, execute c σ = .ok (.ExecuteAs b) σ

/-- `sailExecute_spec` for a compressed instruction `c` that expands to `b`. -/
theorem sailExecute_spec_expand {c b : instruction} (hcb : ExpandsTo c b) {len : Int}
    {pre : State → Prop} {f : State → State} {npc : State → Option (BitVec 64)}
    (hspec : ExecSpec b len pre f npc) {s : State} {σ : SState} (hpre : pre s) (h : R s σ)
    (he : Env σ) :
    ∃ σ', sailExecute c len σ = .ok RETIRE_SUCCESS σ' ∧
      R { f s with pc := (npc s).getD (s.pc + BitVec.ofInt 64 len) } σ' ∧ Env σ' ∧
      σ'.mem = σ.mem ∧ SameCfg σ σ' := by
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) }
  have h1 : R s σ1 := h.insert_other rfl (by decide) _
  have he1 : Env σ1 := he.frame (SameCfg.insert_nextPC σ _)
  obtain ⟨σ2, hx, h2, hc2, hm2, hn⟩ := hspec s σ1 hpre h1 he1 (by simp [σ1])
  refine ⟨{ σ2 with regs := σ2.regs.insert PC ((npc s).getD (Sail.BitVec.addInt s.pc len)) },
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sailExecute, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    have hc1 := hcb σ1
    simp only [σ1] at hx hc1
    simp only [hc1, pure, tick_pc]
    simp only [EStateM.bind] 
    rw [hx]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hn]
  · constructor
    · intro r
      rw [xread_insert_other r rfl]
      exact h2.x r
    · simp [Sail.BitVec.addInt]
  · exact (he1.frame hc2).frame (SameCfg.insert_PC σ2 _)
  · simp [hm2, σ1]
  · exact ((SameCfg.insert_nextPC σ _).trans hc2).trans (SameCfg.insert_PC σ2 _)

theorem c_add_expands (rsd rs2 : regidx) :
    ExpandsTo (.C_ADD (rsd, rs2)) (.RTYPE (rs2, rsd, rsd, rop.ADD)) := fun _ => rfl
theorem c_mv_expands (rd rs2 : regidx) :
    ExpandsTo (.C_MV (rd, rs2)) (.RTYPE (rs2, zreg, rd, rop.ADD)) := fun _ => rfl
theorem c_li_expands (imm : BitVec 6) (rd : regidx) :
    ExpandsTo (.C_LI (imm, rd)) (.ITYPE (Sail.BitVec.signExtend imm 12, zreg, rd, iop.ADDI)) :=
  fun _ => rfl
theorem c_slli_expands (shamt : BitVec 6) (rsd : regidx) :
    ExpandsTo (.C_SLLI (shamt, rsd)) (.SHIFTIOP (shamt, rsd, rsd, sop.SLLI)) := fun _ => rfl
theorem c_j_expands (imm : BitVec 11) :
    ExpandsTo (.C_J imm) (.JAL (Sail.BitVec.signExtend (imm ++ 0#1) 21, zreg)) := fun _ => rfl
theorem c_jalr_expands (rs1 : regidx) :
    ExpandsTo (.C_JALR rs1) (.JALR (0#12, rs1, ra)) := fun _ => rfl
theorem c_ebreak_expands : ExpandsTo (.C_EBREAK ()) (.EBREAK ()) := fun _ => rfl

end RV64.User.SailRefine
