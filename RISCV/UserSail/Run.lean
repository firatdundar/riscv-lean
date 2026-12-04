import RISCV.UserSail.Step

/-!
# Refinement of whole runs

`run_refines`: if the user model runs from `s₀` (`RV64.User.run n s₀`), stopping after `m ≤ n`
successful steps in state `s` (because the fuel ran out or the next step raised an exit), then Sail,
started in a state `σ₀` satisfying the invariant `Inv`, runs `m` iterations of its `try_step` without
waiting or trapping and reaches a state `σ` with `Inv E dom s σ` — integer registers, `pc` and memory
on `dom` agree, and the environments still hold.

The per-step hypotheses (`StepPre`: fetch/access conditions, Sail's decode of the fetched bits, the
refinement contract of the decoded instruction) are required of every user state reachable from `s₀`;
they are stated against `σ₀`, which suffices because they only depend on configuration registers that
`try_step` never changes (`StepCfg`).

`sailRun` iterates `try_step` only. Sail's actual top-level `loop`, with its platform bookkeeping
between steps (`cycle_count`, `tick_clock`: `mcycle`/`mtime`/CLINT, and the HTIF `htif_done` check),
is treated in `Loop` (`loopWhile_refines`, `loop_refines_dec`); the trap handler that follows the
`ecall`/`ebreak` exit in `Trap`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

/-- `m` iterations of Sail's `try_step`, numbered from `k` (the number is only used for tracing). -/
noncomputable def sailRun : Nat → Nat → SailM Unit
  | 0, _ => pure ()
  | m + 1, k => do let _ ← try_step k false; sailRun m (k + 1)

/-- User states reachable from `s₀` by successful steps. -/
inductive Reach (s₀ : State) : State → Prop
  | refl : Reach s₀ s₀
  | step {s s' : State} : Reach s₀ s → RV64.User.step s = .ok s' → Reach s₀ s'

theorem sailRun_succ {m k : Nat} {σ σ1 σ2 : SState} (h1 : try_step k false σ = .ok false σ1)
    (h2 : sailRun m (k + 1) σ1 = .ok () σ2) : sailRun (m + 1) k σ = .ok () σ2 := by
  simp only [sailRun, bind, EStateM.bind, h1, h2]

theorem run_go_refines {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (hpre : ∀ s, Reach s₀ s → StepPre E dom s σ₀) :
    ∀ (n k j : Nat) (s : State) (σ : SState), Reach s₀ s → Inv E dom s σ → StepCfg σ₀ σ →
      ∃ m σ', (RV64.User.run.go n k s).2.1 = k + m ∧ sailRun m j σ = .ok () σ' ∧
        Inv E dom (RV64.User.run.go n k s).1 σ' ∧ StepCfg σ₀ σ' := by
  intro n
  induction n with
  | zero =>
    intro k j s σ _ hinv hc
    exact ⟨0, σ, rfl, rfl, hinv, hc⟩
  | succ n ih =>
    intro k j s σ hreach hinv hc
    simp only [RV64.User.run.go]
    cases hst : RV64.User.step s with
    | error e => exact ⟨0, σ, rfl, rfl, hinv, hc⟩
    | ok s' =>
      simp only
      obtain ⟨σ1, h1, hinv1, hc1⟩ :=
        step_refines hE j hinv ((hpre s hreach).sframe hc) hst
      obtain ⟨m, σ2, hm, h2, hinv2, hc2⟩ :=
        ih (k + 1) (j + 1) s' σ1 (hreach.step hst) hinv1 (hc.trans hc1)
      exact ⟨m + 1, σ2, by rw [hm]; omega, sailRun_succ h1 h2, hinv2, hc2⟩

/-- **Run refinement.** The user model's `run n s₀` performs some number `m` of successful steps and
ends in state `(run n s₀).1`; Sail's `try_step`, iterated `m` times from `σ₀`, reaches a related
state. -/
theorem run_refines {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n k : Nat)
    (hinv : Inv E dom s₀ σ₀) (hpre : ∀ s, Reach s₀ s → StepPre E dom s σ₀) :
    ∃ σ, sailRun (RV64.User.run n s₀).2.1 k σ₀ = .ok () σ ∧
      Inv E dom (RV64.User.run n s₀).1 σ ∧ StepCfg σ₀ σ := by
  obtain ⟨m, σ, hm, h, hinv', hc⟩ :=
    run_go_refines hE hpre n 0 k s₀ σ₀ Reach.refl hinv (StepCfg.refl _)
  refine ⟨σ, ?_, hinv', hc⟩
  simp only [RV64.User.run, hm, Nat.zero_add]
  exact h

/-! ## The exit case: `ecall` / `ebreak`

Where the user model stops with `ecall`/`ebreak`, Sail's `run_hart_active` reports a `Trap` after only
setting `nextPC`. `try_step` then runs `set_next_pc (← exception_handler .Machine exc pc)`; since
`exception_delegatee` never delegates below the current (machine) privilege, this is the M-mode
`trap_handler`: `mcause` := 11 (M-mode `ecall`) or 3 (`ebreak`), `MPIE := MIE`, `MIE := 0`, `MPP := M`,
`mtval` := 0 for `ecall` (for `ebreak`, `pc` or 0 per `software_breakpoint_writes_xtval`), `mepc := pc`,
`cur_privilege := M`, and the next `PC` is the `mtvec` vector (`prepare_trap_vector`). It is the *start*
of the program's trap handler, not a halt. In the
user model `ecall`/`ebreak` are the observable end of the run, so the refinement ends at the trap. -/

theorem execCore_trap {D X : instruction} (hr : Runs D X) {len : Int} {σ : SState} {v : BitVec 64}
    (hpc : σ.regs.get? PC = some v) {res : ExecutionResult}
    (hres : ∀ o, res ≠ .ExecuteAs o)
    (hX : execute X { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt v len) } =
      .ok res { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt v len) }) :
    execCore D len σ = .ok res { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt v len) } := by
  simp only [execCore, bind, EStateM.bind, readReg_of_get hpc, LeanRV64D.writeReg, PreSail.writeReg,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  rcases hr with rfl | hexp
  · rw [hX]; cases res <;> first | rfl | exact absurd rfl (hres _)
  · rw [hexp]; simp only; rw [hX]

/-- **Exit refinement.** If the instruction the user model fetches at `s` makes Sail trap (`hX`; e.g.
`execute_ecall`, `execute_ebreak` give this for `ECALL`/`EBREAK`), Sail's `run_hart_active` returns
that `Trap` with only `nextPC` changed. -/
theorem exit_trap {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : Inv E dom s σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false)
    {D X : instruction} (hdec : SailDecodes E s D) (hruns : Runs D X) {t : _}
    (hX : ∀ σ', R s σ' → Env σ' → execute X σ' = .ok (.Trap t) σ') :
    ∃ (ib : BitVec 32) (len : Int), (len = 2 ∨ len = 4) ∧ run_hart_active k σ =
      .ok (.Step_Execute (.Trap t, ib)) { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) } := by
  obtain ⟨h, he, hm, hs, hr, hE⟩ := hinv
  have hfetch := fetch_ok h he hm hr hpc0 hf
  have hres : ∀ o, ExecutionResult.Trap t ≠ .ExecuteAs o := fun _ h => by cases h
  unfold SailDecodes at hdec
  have hX' : ∀ len : Int, execute X { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) } =
      .ok (.Trap t) { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) } := fun len =>
    hX _ (h.insert_other (reg := nextPC) rfl (by decide) _) (he.frame (SameCfg.insert_nextPC σ _))
  cases hcr : isRVC (s.read16 s.pc)
  · simp only [hcr, if_false, Bool.false_eq_true] at hdec hfetch
    exact ⟨_, 4, Or.inr rfl, run_hart_active_base k _ D he hm hs hfetch (hdec σ hE) ⟨_, h.pc⟩
      (execCore_trap hruns h.pc hres (hX' 4))⟩
  · simp only [hcr, if_true] at hdec hfetch
    exact ⟨_, 2, Or.inl rfl, run_hart_active_rvc k _ D he hm hs hfetch (hdec σ hE) ⟨_, h.pc⟩
      (execCore_trap hruns h.pc hres (hX' 2))⟩

/-- `ecall`: the user model stops with `.ecall`; Sail traps with a machine-mode environment call at `pc`. -/
theorem exit_ecall {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : Inv E dom s σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false) {len : BitVec 64}
    (hfu : RV64.User.fetch s = some (.ecall, len)) {D : instruction} (hdec : SailDecodes E s D)
    (hruns : Runs D (.ECALL ())) :
    RV64.User.step s = .error .ecall ∧ ∃ (ib : BitVec 32) (n : Int), run_hart_active k σ =
      .ok (.Step_Execute (.Trap (Privilege.Machine,
        { trap := ExceptionType.E_M_EnvCall (), excinfo := none, ext := none }, s.pc), ib))
        { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc n) } := by
  refine ⟨by simp [RV64.User.step, hfu, exec_ecall], ?_⟩
  obtain ⟨ib, n, -, hx⟩ := exit_trap k hinv hf hpc0 hdec hruns (fun σ' h he => execute_ecall h he)
  exact ⟨ib, n, hx⟩

/-- `ebreak`: the user model stops with `.ebreak`; Sail traps with a software breakpoint at `pc`. -/
theorem exit_ebreak {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : Inv E dom s σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false) {len : BitVec 64}
    (hfu : RV64.User.fetch s = some (.ebreak, len)) {D : instruction} (hdec : SailDecodes E s D)
    (hruns : Runs D (.EBREAK ())) :
    RV64.User.step s = .error .ebreak ∧ ∃ (ib : BitVec 32) (n : Int), run_hart_active k σ =
      .ok (.Step_Execute (.Trap (Privilege.Machine,
        make_sync_exception (ExceptionType.E_Breakpoint breakpoint_cause.Brk_Software) s.pc, s.pc), ib))
        { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc n) } := by
  refine ⟨by simp [RV64.User.step, hfu, exec_ebreak], ?_⟩
  obtain ⟨ib, n, -, hx⟩ := exit_trap k hinv hf hpc0 hdec hruns (fun σ' h he => execute_ebreak h he)
  exact ⟨ib, n, hx⟩

end RV64.User.SailRefine
