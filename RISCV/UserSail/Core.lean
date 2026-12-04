import RISCV.User.Exec
import RISCV.SailToRV64
import RISCV.SailPureToInstructions

/-!
# Refinement of the user-mode model by the Sail model

Links `RV64.User` (the executable model) to the official Sail RISC-V model (`LeanRV64D`), so that
facts proven about the user model transfer to Sail.

* `R s σ` relates a user-model state `s` to a Sail state `σ`: integer registers and `pc` agree.
* `Env σ` fixes the Sail configuration the user model assumes: machine mode, `misa.C` set (2-byte
  aligned jump targets are legal), landing pads (`Zicfilp`) disabled.
* `sailExecute ins len` is the execute-and-commit core of Sail's step: `nextPC := PC + len`,
  `execute ins` (re-run once on `ExecuteAs`), then `tick_pc` (`PC := nextPC`).
* `toSail i` is the Sail `instruction` corresponding to a user instruction `i`.

**Main theorem** (`exec_refines`): if `exec i len s = .ok s'`, `toSail i = some ins`, `R s σ` and
`Env σ` (and `pc`/offsets are even, as they are for decoded code), then
`sailExecute ins len σ = .ok RETIRE_SUCCESS σ'` with `R s' σ'` and `Env σ'`.

Covered so far: `lui`, `auipc`, `jal`, `jalr`, all branches, and every integer register/immediate
operation of the model (RV64I, M, Zba, Zbb, Zbs, Zbkb, Zicond). The pure per-operation equalities are
inherited from `RISCV.SailToRV64` and `RISCV.SailPureToInstructions`, except `rori`, whose existing
lemma only covers 5-bit amounts (`zbb_rori_eq6` here covers the full 6-bit range).

Not yet covered (the theorem says nothing about them): loads/stores and memory, A, F/D, Zicsr,
`fence`/`fence.i`, `ecall`/`ebreak` (and the correspondence of the user model's error exits with Sail
traps), fetch and decode (`decode32`/`decode16` vs. Sail's `ext_decode`/`ext_decode_compressed`),
and the rest of Sail's `try_step` (interrupt check, `minstret`, RVFI bookkeeping).

Statements about `execute` report Sail's own axioms under `#print axioms` (its floating-point and
platform primitives are axioms, and `execute` mentions them in other branches; no proof step here
relies on them, and `scripts/deaxiomatize_sail.py` removes them). The only other axioms beyond
Lean's standard three are `bv_decide` certificates, here (`update0`) and in the inherited lemmas.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

-- Simp sets below are shared across many instruction cases; not every lemma fires in every case.
set_option linter.unusedSimpArgs false

namespace RV64.User.SailRefine

abbrev SState :=
  Sail.ConcurrencyInterfaceV1.SequentialState RegisterType Sail.ConcurrencyInterfaceV1.trivialChoiceSource

/-- Value of integer register `x r` in a Sail state (`none` if the register map lacks it). -/
def xread (r : BitVec 5) (σ : SState) : Option (BitVec 64) :=
  match r.toNat with
  | 0 => some 0
  | 1 => σ.regs.get? x1 | 2 => σ.regs.get? x2 | 3 => σ.regs.get? x3 | 4 => σ.regs.get? x4
  | 5 => σ.regs.get? x5 | 6 => σ.regs.get? x6 | 7 => σ.regs.get? x7 | 8 => σ.regs.get? x8
  | 9 => σ.regs.get? x9 | 10 => σ.regs.get? x10 | 11 => σ.regs.get? x11 | 12 => σ.regs.get? x12
  | 13 => σ.regs.get? x13 | 14 => σ.regs.get? x14 | 15 => σ.regs.get? x15
  | 16 => σ.regs.get? x16 | 17 => σ.regs.get? x17 | 18 => σ.regs.get? x18
  | 19 => σ.regs.get? x19 | 20 => σ.regs.get? x20 | 21 => σ.regs.get? x21
  | 22 => σ.regs.get? x22 | 23 => σ.regs.get? x23 | 24 => σ.regs.get? x24
  | 25 => σ.regs.get? x25 | 26 => σ.regs.get? x26 | 27 => σ.regs.get? x27
  | 28 => σ.regs.get? x28 | 29 => σ.regs.get? x29 | 30 => σ.regs.get? x30
  | _ => σ.regs.get? x31

/-- Sail state after writing `v` to integer register `x r` (no-op for `x0`). -/
def xwrite (r : BitVec 5) (v : BitVec 64) (σ : SState) : SState :=
  match r.toNat with
  | 0 => σ
  | 1 => { σ with regs := σ.regs.insert x1 v } | 2 => { σ with regs := σ.regs.insert x2 v }
  | 3 => { σ with regs := σ.regs.insert x3 v } | 4 => { σ with regs := σ.regs.insert x4 v }
  | 5 => { σ with regs := σ.regs.insert x5 v } | 6 => { σ with regs := σ.regs.insert x6 v }
  | 7 => { σ with regs := σ.regs.insert x7 v } | 8 => { σ with regs := σ.regs.insert x8 v }
  | 9 => { σ with regs := σ.regs.insert x9 v } | 10 => { σ with regs := σ.regs.insert x10 v }
  | 11 => { σ with regs := σ.regs.insert x11 v } | 12 => { σ with regs := σ.regs.insert x12 v }
  | 13 => { σ with regs := σ.regs.insert x13 v } | 14 => { σ with regs := σ.regs.insert x14 v }
  | 15 => { σ with regs := σ.regs.insert x15 v } | 16 => { σ with regs := σ.regs.insert x16 v }
  | 17 => { σ with regs := σ.regs.insert x17 v } | 18 => { σ with regs := σ.regs.insert x18 v }
  | 19 => { σ with regs := σ.regs.insert x19 v } | 20 => { σ with regs := σ.regs.insert x20 v }
  | 21 => { σ with regs := σ.regs.insert x21 v } | 22 => { σ with regs := σ.regs.insert x22 v }
  | 23 => { σ with regs := σ.regs.insert x23 v } | 24 => { σ with regs := σ.regs.insert x24 v }
  | 25 => { σ with regs := σ.regs.insert x25 v } | 26 => { σ with regs := σ.regs.insert x26 v }
  | 27 => { σ with regs := σ.regs.insert x27 v } | 28 => { σ with regs := σ.regs.insert x28 v }
  | 29 => { σ with regs := σ.regs.insert x29 v } | 30 => { σ with regs := σ.regs.insert x30 v }
  | _ => { σ with regs := σ.regs.insert x31 v }

/-! ## Register-file lemmas -/

theorem rX_bits_of_xread {r : BitVec 5} {σ : SState} {v : BitVec 64} (h : xread r σ = some v) :
    rX_bits (regidx.Regidx r) σ = .ok v σ := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · simp only [xread] at h; simp at h
                                     simp [rX_bits, rX, bind, EStateM.bind, pure, EStateM.pure,
                                       regval_from_reg, Sail.BitVec.toNatInt, LeanRV64D.readReg,
                                       PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
                                       h, zero_reg]
                                     try (subst h; rfl))
  omega

theorem wX_bits_eq (r : BitVec 5) (v : BitVec 64) (σ : SState) :
    wX_bits (regidx.Regidx r) v σ = .ok () (xwrite r v σ) := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · rfl)
  omega

/-- The Sail register backing `x r` for `r ≠ 0` (`x0` is mapped to `PC`, and never used as such). -/
def xidx (r : BitVec 5) : Register :=
  match r.toNat with
  | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8
  | 9 => x9 | 10 => x10 | 11 => x11 | 12 => x12 | 13 => x13 | 14 => x14 | 15 => x15
  | 16 => x16 | 17 => x17 | 18 => x18 | 19 => x19 | 20 => x20 | 21 => x21 | 22 => x22
  | 23 => x23 | 24 => x24 | 25 => x25 | 26 => x26 | 27 => x27 | 28 => x28 | 29 => x29
  | 30 => x30 | 31 => x31 | _ => PC

/-- Left inverse of `xidx` on `x1..x31`; every other register maps to `0`. -/
def xnum : Register → Nat
  | x1 => 1 | x2 => 2 | x3 => 3 | x4 => 4 | x5 => 5 | x6 => 6 | x7 => 7 | x8 => 8
  | x9 => 9 | x10 => 10 | x11 => 11 | x12 => 12 | x13 => 13 | x14 => 14 | x15 => 15
  | x16 => 16 | x17 => 17 | x18 => 18 | x19 => 19 | x20 => 20 | x21 => 21 | x22 => 22
  | x23 => 23 | x24 => 24 | x25 => 25 | x26 => 26 | x27 => 27 | x28 => 28 | x29 => 29
  | x30 => 30 | x31 => 31 | _ => 0

theorem xnum_xidx (r : BitVec 5) : xnum (xidx r) = r.toNat := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · rfl)
  omega

theorem xidx_ne {r r' : BitVec 5} (h : r ≠ r') : xidx r ≠ xidx r' := by
  intro he
  have := congrArg xnum he
  rw [xnum_xidx, xnum_xidx] at this
  exact h (BitVec.eq_of_toNat_eq this)

theorem xidx_ne_of_xnum {r : BitVec 5} {reg : Register} (hr : r ≠ 0) (h : xnum reg = 0) :
    xidx r ≠ reg := by
  intro he
  have := xnum_xidx r
  rw [he, h] at this
  exact hr (BitVec.eq_of_toNat_eq (by simp [← this]))

/-- `xread r` only looks at register `xidx r`. -/
theorem xread_congr {r : BitVec 5} {σ σ' : SState}
    (h : ∀ reg, reg = xidx r → σ.regs.get? reg = σ'.regs.get? reg) : xread r σ = xread r σ' := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · simp only [xread]; first | rfl | exact h _ rfl)
  omega

/-- `xwrite r` only changes register `xidx r`. -/
theorem xwrite_get_of_ne {r : BitVec 5} {reg : Register} (v : BitVec 64) (σ : SState)
    (h : reg ≠ xidx r) : (xwrite r v σ).regs.get? reg = σ.regs.get? reg := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n
              · simp only [xidx, BitVec.toNat] at h
                simp only [xwrite, BitVec.toNat]
                try rfl
                try (have h' := Ne.symm h; simp [Std.ExtDHashMap.get?_insert, h']))
  omega

theorem xread_xwrite_self {r : BitVec 5} (hr : r ≠ 0) (v : BitVec 64) (σ : SState) :
    xread r (xwrite r v σ) = some v := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · simp_all [xread, xwrite])
  omega

theorem xread_zero (σ : SState) : xread 0 σ = some 0 := rfl

theorem xwrite_zero (v : BitVec 64) (σ : SState) : xwrite 0 v σ = σ := rfl

theorem xread_xwrite_of_ne {r r' : BitVec 5} (h : r' ≠ r) (v : BitVec 64) (σ : SState) :
    xread r' (xwrite r v σ) = xread r' σ := by
  by_cases h0 : r' = 0
  · subst h0; rfl
  apply xread_congr
  rintro reg rfl
  exact xwrite_get_of_ne v σ (xidx_ne h)

theorem xread_xwrite (r r' : BitVec 5) (v : BitVec 64) (σ : SState) :
    xread r' (xwrite r v σ) = if r ≠ 0 ∧ r' = r then some v else xread r' σ := by
  by_cases h : r' = r
  · subst h
    by_cases h0 : r' = 0
    · subst h0; rfl
    · simp only [ne_eq, h0, not_false_eq_true, and_self, ↓reduceIte, xread_xwrite_self h0]
  · simp [h, xread_xwrite_of_ne h]

theorem xwrite_mem (r : BitVec 5) (v : BitVec 64) (σ : SState) : (xwrite r v σ).mem = σ.mem := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · rfl)
  omega

theorem xwrite_get_PC (r : BitVec 5) (v : BitVec 64) (σ : SState) :
    (xwrite r v σ).regs.get? PC = σ.regs.get? PC := by
  by_cases h0 : r = 0
  · subst h0; rfl
  exact xwrite_get_of_ne v σ (xidx_ne_of_xnum h0 rfl).symm

theorem xwrite_get_nextPC (r : BitVec 5) (v : BitVec 64) (σ : SState) :
    (xwrite r v σ).regs.get? nextPC = σ.regs.get? nextPC := by
  by_cases h0 : r = 0
  · subst h0; rfl
  exact xwrite_get_of_ne v σ (xidx_ne_of_xnum h0 rfl).symm

/-- Writing a register other than `x1..x31` leaves the integer register file unchanged. -/
theorem xread_insert_other (r : BitVec 5) {reg : Register} (hreg : xnum reg = 0)
    (v : RegisterType reg) (σ : SState) :
    xread r { σ with regs := σ.regs.insert reg v } = xread r σ := by
  by_cases h0 : r = 0
  · subst h0; rfl
  apply xread_congr
  rintro _ rfl
  rw [Std.ExtDHashMap.get?_insert]
  simp [xidx_ne_of_xnum h0 hreg |>.symm]

/-! ## The refinement relation -/

theorem State.getX_setX (s : State) (r r' : BitVec 5) (v : BitVec 64) :
    (s.setX r v).getX r' = if r ≠ 0 ∧ r' = r then v else s.getX r' := by
  unfold State.getX State.setX
  by_cases h0 : r = 0#5
  · subst h0; simp
  by_cases h0' : r' = 0#5
  · subst h0'
    have : (0#5 : BitVec 5) ≠ r := Ne.symm h0
    simp [h0, this]
  by_cases he : r' = r
  · subst he; simp [h0]
  · have : r.toNat ≠ r'.toNat := fun h => he (BitVec.eq_of_toNat_eq h).symm
    simp [h0, h0', he, this]

/-- `R s σ`: the user-model state `s` and the Sail state `σ` agree on the integer registers and the
program counter. (Memory, floating-point registers, `fcsr` and the reservation are not yet related.) -/
structure R (s : State) (σ : SState) : Prop where
  x : ∀ r, xread r σ = some (s.getX r)
  pc : σ.regs.get? PC = some s.pc

theorem R.rX {s : State} {σ : SState} (h : R s σ) (r : BitVec 5) :
    rX_bits (regidx.Regidx r) σ = .ok (s.getX r) σ :=
  rX_bits_of_xread (h.x r)

theorem R.setX {s : State} {σ : SState} (h : R s σ) (r : BitVec 5) (v : BitVec 64) :
    R (s.setX r v) (xwrite r v σ) where
  x r' := by rw [xread_xwrite, State.getX_setX]; split <;> simp_all [h.x r']
  pc := by
    rw [xwrite_get_PC, h.pc]
    unfold State.setX; split <;> rfl

theorem R.insert_other {s : State} {σ : SState} (h : R s σ) {reg : Register} (hreg : xnum reg = 0)
    (hpc : reg ≠ PC) (v : RegisterType reg) : R s { σ with regs := σ.regs.insert reg v } where
  x r := by rw [xread_insert_other r hreg]; exact h.x r
  pc := by
    rw [Std.ExtDHashMap.get?_insert]
    simp [hpc, h.pc]

/-! ## Sail's skeletons under the relation -/

theorem skeleton_binary_R {s : State} {σ : SState} (h : R s σ) (rs2 rs1 rd : BitVec 5)
    (f : BitVec 64 → BitVec 64 → BitVec 64) :
    skeleton_binary (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) f σ
      = .ok RETIRE_SUCCESS (xwrite rd (f (s.getX rs1) (s.getX rs2)) σ) := by
  simp [skeleton_binary, bind, EStateM.bind, h.rX, wX_bits_eq, pure, EStateM.pure]

theorem skeleton_unary_R {s : State} {σ : SState} (h : R s σ) (rs1 rd : BitVec 5)
    (f : BitVec 64 → BitVec 64) :
    skeleton_unary (regidx.Regidx rs1) (regidx.Regidx rd) f σ
      = .ok RETIRE_SUCCESS (xwrite rd (f (s.getX rs1)) σ) := by
  simp [skeleton_unary, bind, EStateM.bind, h.rX, wX_bits_eq, pure, EStateM.pure]

theorem skeleton_binary_congr {rs2 rs1 rd : regidx} {f g : BitVec 64 → BitVec 64 → BitVec 64}
    (hfg : ∀ a b, f a b = g a b) : skeleton_binary rs2 rs1 rd f = skeleton_binary rs2 rs1 rd g := by
  have : f = g := funext fun a => funext fun b => hfg a b
  rw [this]

theorem skeleton_unary_congr {rs1 rd : regidx} {f g : BitVec 64 → BitVec 64}
    (hfg : ∀ a, f a = g a) : skeleton_unary rs1 rd f = skeleton_unary rs1 rd g := by
  have : f = g := funext hfg
  rw [this]

/-! ## Sail's execute phase

In Sail, one step of an active hart without a pending interrupt fetches and decodes an instruction
(`run_hart_active`), sets `nextPC := PC + len`, runs `execute` (re-running it once on `ExecuteAs`),
and then, back in `try_step`, commits `PC := nextPC` with `tick_pc`. `sailExecute` is exactly that
execute-and-commit core; fetch/decode, interrupts and the `minstret`/RVFI bookkeeping around it are
not modelled here. -/

noncomputable def sailExecute (ins : instruction) (len : Int) : SailM ExecutionResult := do
  LeanRV64D.writeReg nextPC (Sail.BitVec.addInt (← LeanRV64D.readReg PC) len)
  let r ← match (← execute ins) with
    | .ExecuteAs other => execute other
    | r => pure r
  tick_pc ()
  pure r

/-- `sailExecute` without the `ExecuteAs` redirection: `execute ins` itself retires. When `ins`
retires directly the two coincide (`sailExecute_of_one`); a compressed instruction `c` expanding to `b`
satisfies `sailExecute c = sailExecute1 b` (Sail follows at most one `ExecuteAs`). -/
noncomputable def sailExecute1 (ins : instruction) (len : Int) : SailM ExecutionResult := do
  LeanRV64D.writeReg nextPC (Sail.BitVec.addInt (← LeanRV64D.readReg PC) len)
  let r ← execute ins
  tick_pc ()
  pure r

theorem preReadReg_of_get {σ : SState} {reg : Register} {v : RegisterType reg}
    (h : σ.regs.get? reg = some v) : (PreSail.readReg reg : SailM _) σ = .ok v σ := by
  simp [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, h, pure, EStateM.pure]

theorem readReg_of_get {σ : SState} {reg : Register} {v : RegisterType reg}
    (h : σ.regs.get? reg = some v) : LeanRV64D.readReg reg σ = .ok v σ := by
  simp [LeanRV64D.readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, h, pure, EStateM.pure]

/-! ## The Sail environment

Facts about the Sail state outside the user-visible architecture that the refinement needs: the hart
runs in machine mode (so there is no address translation), compressed instructions are enabled
(`misa.C`, so jump targets need only be 2-byte aligned) and landing pads are disabled (`Zicfilp`
off). These registers are never written by the instructions covered here. -/

structure Env (σ : SState) : Prop where
  priv : σ.regs.get? cur_privilege = some Privilege.Machine
  misa : ∃ m, σ.regs.get? misa = some m ∧ _get_Misa_C m = 1#1
  seccfg : ∃ c, σ.regs.get? mseccfg = some c ∧ _get_Seccfg_MLPE c = 0#1

/-- `σ'` agrees with `σ` on every register except `x1..x31`, `PC` and `nextPC`. -/
def SameCfg (σ σ' : SState) : Prop :=
  ∀ reg, xnum reg = 0 → reg ≠ PC → reg ≠ nextPC → σ'.regs.get? reg = σ.regs.get? reg

theorem Env.frame {σ σ' : SState} (h : Env σ) (hf : SameCfg σ σ') : Env σ' where
  priv := by rw [hf _ rfl (by decide) (by decide)]; exact h.priv
  misa := by rw [hf _ rfl (by decide) (by decide)]; exact h.misa
  seccfg := by rw [hf _ rfl (by decide) (by decide)]; exact h.seccfg

theorem SameCfg.xwrite (r : BitVec 5) (v : BitVec 64) (σ : SState) : SameCfg σ (xwrite r v σ) := by
  intro reg hreg _ _
  by_cases h0 : r = 0
  · subst h0; rfl
  exact xwrite_get_of_ne v σ (xidx_ne_of_xnum h0 hreg).symm

theorem SameCfg.insert_PC (σ : SState) (v : BitVec 64) :
    SameCfg σ { σ with regs := σ.regs.insert PC v } := by
  intro reg _ hpc _
  rw [Std.ExtDHashMap.get?_insert]; simp [Ne.symm hpc]

theorem SameCfg.insert_nextPC (σ : SState) (v : BitVec 64) :
    SameCfg σ { σ with regs := σ.regs.insert nextPC v } := by
  intro reg _ _ hn
  rw [Std.ExtDHashMap.get?_insert]; simp [Ne.symm hn]

theorem Env.zca {σ : SState} (h : Env σ) : currentlyEnabled extension.Ext_Zca σ = .ok true σ := by
  obtain ⟨m, hm, hc⟩ := h.misa
  rw [currentlyEnabled, currentlyEnabled]
  simp [hartSupports, bind, EStateM.bind, pure, EStateM.pure, readReg_of_get hm, hc,
    LeanRV64D.Functions.not, LeanRV64D.Functions.xlen]

theorem Env.nolp {σ : SState} (h : Env σ) :
    currentlyEnabled extension.Ext_Zicfilp σ = .ok false σ := by
  obtain ⟨c, hc, hl⟩ := h.seccfg
  rw [currentlyEnabled, currentlyEnabled]
  simp [hartSupports, bind, EStateM.bind, pure, EStateM.pure, readReg_of_get hc, hl,
    readReg_of_get h.priv, get_xLPE, bool_bit_backwards]

/-! ## Execute-phase specifications -/

/-- `execute ins` refines the user-model update `f`, which changes only integer registers: it
writes (at most) one integer register. -/
def RegStep (ins : instruction) (f : State → State) : Prop :=
  ∀ s σ, R s σ → ∃ r v, execute ins σ = .ok RETIRE_SUCCESS (xwrite r v σ) ∧ R (f s) (xwrite r v σ)

/-- `execute ins`, started with `nextPC = PC + len` in a state related to `s` that satisfies `pre`,
retires in a state related to `f s` (whose `pc` is still `s.pc`) with `nextPC` set to `npc s`, or
left unchanged if `npc s = none`. -/
def ExecSpec (ins : instruction) (len : Int) (pre : State → Prop) (f : State → State)
    (npc : State → Option (BitVec 64)) : Prop :=
  ∀ s σ, pre s → R s σ → Env σ → σ.regs.get? nextPC = some (Sail.BitVec.addInt s.pc len) →
    ∃ σ', execute ins σ = .ok RETIRE_SUCCESS σ' ∧ R (f s) σ' ∧ SameCfg σ σ' ∧ σ'.mem = σ.mem ∧
      σ'.regs.get? nextPC = some ((npc s).getD (Sail.BitVec.addInt s.pc len))

theorem RegStep.spec {ins : instruction} {f : State → State} (h : RegStep ins f) (len : Int) :
    ExecSpec ins len (fun _ => True) f (fun _ => none) := by
  intro s σ _ hR _ hn
  obtain ⟨r, v, he, hR'⟩ := h s σ hR
  exact ⟨_, he, hR', SameCfg.xwrite r v σ, xwrite_mem .., by rw [xwrite_get_nextPC, hn]; rfl⟩

theorem sailExecute_spec {ins : instruction} {len : Int} {pre : State → Prop} {f : State → State}
    {npc : State → Option (BitVec 64)} (hspec : ExecSpec ins len pre f npc) {s : State} {σ : SState} (hpre : pre s) (h : R s σ)
    (he : Env σ) :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧
      R { f s with pc := (npc s).getD (s.pc + BitVec.ofInt 64 len) } σ' ∧ Env σ' ∧
      σ'.mem = σ.mem ∧ SameCfg σ σ' ∧ sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) }
  have h1 : R s σ1 := h.insert_other rfl (by decide) _
  have he1 : Env σ1 := he.frame (SameCfg.insert_nextPC σ _)
  obtain ⟨σ2, hx, h2, hc2, hm2, hn⟩ := hspec s σ1 hpre h1 he1 (by simp [σ1])
  refine ⟨{ σ2 with regs := σ2.regs.insert PC ((npc s).getD (Sail.BitVec.addInt s.pc len)) },
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sailExecute, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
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
  · intro reg h0 h1 h2
    rw [SameCfg.insert_PC σ2 _ reg h0 h1 h2, hc2 reg h0 h1 h2, SameCfg.insert_nextPC σ _ reg h0 h1 h2]
  · simp only [sailExecute1, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hn]

/-! ## Instruction translation

`toSail i` is the Sail `instruction` that the Sail decoder produces for the encoding of `i`.
(That the decoders agree is a separate obligation, not yet proven here.) -/

abbrev rr (r : Reg) : regidx := regidx.Regidx r

noncomputable def opToSail (op : ROp) (rd rs1 rs2 : Reg) : instruction :=
  match op with
  | .add => .RTYPE (rr rs2, rr rs1, rr rd, rop.ADD)
  | .sub => .RTYPE (rr rs2, rr rs1, rr rd, rop.SUB)
  | .sll => .RTYPE (rr rs2, rr rs1, rr rd, rop.SLL)
  | .slt => .RTYPE (rr rs2, rr rs1, rr rd, rop.SLT)
  | .sltu => .RTYPE (rr rs2, rr rs1, rr rd, rop.SLTU)
  | .xor => .RTYPE (rr rs2, rr rs1, rr rd, rop.XOR)
  | .srl => .RTYPE (rr rs2, rr rs1, rr rd, rop.SRL)
  | .sra => .RTYPE (rr rs2, rr rs1, rr rd, rop.SRA)
  | .or => .RTYPE (rr rs2, rr rs1, rr rd, rop.OR)
  | .and => .RTYPE (rr rs2, rr rs1, rr rd, rop.AND)
  | .addw => .RTYPEW (rr rs2, rr rs1, rr rd, ropw.ADDW)
  | .subw => .RTYPEW (rr rs2, rr rs1, rr rd, ropw.SUBW)
  | .sllw => .RTYPEW (rr rs2, rr rs1, rr rd, ropw.SLLW)
  | .srlw => .RTYPEW (rr rs2, rr rs1, rr rd, ropw.SRLW)
  | .sraw => .RTYPEW (rr rs2, rr rs1, rr rd, ropw.SRAW)
  | .mul => .MUL (rr rs2, rr rs1, rr rd, { result_part := VectorHalf.Low, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Signed })
  | .mulh => .MUL (rr rs2, rr rs1, rr rd, { result_part := VectorHalf.High, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Signed })
  | .mulhsu => .MUL (rr rs2, rr rs1, rr rd, { result_part := VectorHalf.High, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Unsigned })
  | .mulhu => .MUL (rr rs2, rr rs1, rr rd, { result_part := VectorHalf.High, signed_rs1 := Signedness.Unsigned, signed_rs2 := Signedness.Unsigned })
  | .div => .DIV (rr rs2, rr rs1, rr rd, false)
  | .divu => .DIV (rr rs2, rr rs1, rr rd, true)
  | .rem => .REM (rr rs2, rr rs1, rr rd, false)
  | .remu => .REM (rr rs2, rr rs1, rr rd, true)
  | .mulw => .MULW (rr rs2, rr rs1, rr rd)
  | .divw => .DIVW (rr rs2, rr rs1, rr rd, false)
  | .divuw => .DIVW (rr rs2, rr rs1, rr rd, true)
  | .remw => .REMW (rr rs2, rr rs1, rr rd, false)
  | .remuw => .REMW (rr rs2, rr rs1, rr rd, true)
  | .adduw => .ZBA_RTYPEUW (rr rs2, rr rs1, rr rd, 0#2)
  | .sh1add => .ZBA_RTYPE (rr rs2, rr rs1, rr rd, 1#2)
  | .sh2add => .ZBA_RTYPE (rr rs2, rr rs1, rr rd, 2#2)
  | .sh3add => .ZBA_RTYPE (rr rs2, rr rs1, rr rd, 3#2)
  | .sh1adduw => .ZBA_RTYPEUW (rr rs2, rr rs1, rr rd, 1#2)
  | .sh2adduw => .ZBA_RTYPEUW (rr rs2, rr rs1, rr rd, 2#2)
  | .sh3adduw => .ZBA_RTYPEUW (rr rs2, rr rs1, rr rd, 3#2)
  | .andn => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.ANDN)
  | .orn => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.ORN)
  | .xnor => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.XNOR)
  | .max => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.MAX)
  | .maxu => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.MAXU)
  | .min => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.MIN)
  | .minu => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.MINU)
  | .rol => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.ROL)
  | .ror => .ZBB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbb.ROR)
  | .rolw => .ZBB_RTYPEW (rr rs2, rr rs1, rr rd, bropw_zbb.ROLW)
  | .rorw => .ZBB_RTYPEW (rr rs2, rr rs1, rr rd, bropw_zbb.RORW)
  | .bclr => .ZBS_RTYPE (rr rs2, rr rs1, rr rd, brop_zbs.BCLR)
  | .bext => .ZBS_RTYPE (rr rs2, rr rs1, rr rd, brop_zbs.BEXT)
  | .binv => .ZBS_RTYPE (rr rs2, rr rs1, rr rd, brop_zbs.BINV)
  | .bset => .ZBS_RTYPE (rr rs2, rr rs1, rr rd, brop_zbs.BSET)
  | .pack => .ZBKB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbkb.PACK)
  | .packh => .ZBKB_RTYPE (rr rs2, rr rs1, rr rd, brop_zbkb.PACKH)
  | .packw => .ZBKB_PACKW (rr rs2, rr rs1, rr rd)
  | .czeroeqz => .ZICOND_RTYPE (rr rs2, rr rs1, rr rd, zicondop.CZERO_EQZ)
  | .czeronez => .ZICOND_RTYPE (rr rs2, rr rs1, rr rd, zicondop.CZERO_NEZ)

noncomputable def opImmToSail (op : IOp) (rd rs1 : Reg) (imm : BitVec 12) : instruction :=
  match op with
  | .addi => .ITYPE (imm, rr rs1, rr rd, iop.ADDI)
  | .slti => .ITYPE (imm, rr rs1, rr rd, iop.SLTI)
  | .sltiu => .ITYPE (imm, rr rs1, rr rd, iop.SLTIU)
  | .xori => .ITYPE (imm, rr rs1, rr rd, iop.XORI)
  | .ori => .ITYPE (imm, rr rs1, rr rd, iop.ORI)
  | .andi => .ITYPE (imm, rr rs1, rr rd, iop.ANDI)
  | .addiw => .ADDIW (imm, rr rs1, rr rd)

noncomputable def shiftImmToSail (op : ShOp) (rd rs1 : Reg) (sh : BitVec 6) : instruction :=
  match op with
  | .slli => .SHIFTIOP (sh, rr rs1, rr rd, sop.SLLI)
  | .srli => .SHIFTIOP (sh, rr rs1, rr rd, sop.SRLI)
  | .srai => .SHIFTIOP (sh, rr rs1, rr rd, sop.SRAI)
  | .rori => .RORI (sh, rr rs1, rr rd)
  | .bclri => .ZBS_IOP (sh, rr rs1, rr rd, biop_zbs.BCLRI)
  | .bexti => .ZBS_IOP (sh, rr rs1, rr rd, biop_zbs.BEXTI)
  | .binvi => .ZBS_IOP (sh, rr rs1, rr rd, biop_zbs.BINVI)
  | .bseti => .ZBS_IOP (sh, rr rs1, rr rd, biop_zbs.BSETI)
  | .slliuw => .SLLIUW (sh, rr rs1, rr rd)

noncomputable def shiftImmWToSail (op : ShWOp) (rd rs1 : Reg) (sh : BitVec 5) : instruction :=
  match op with
  | .slliw => .SHIFTIWOP (sh, rr rs1, rr rd, sopw.SLLIW)
  | .srliw => .SHIFTIWOP (sh, rr rs1, rr rd, sopw.SRLIW)
  | .sraiw => .SHIFTIWOP (sh, rr rs1, rr rd, sopw.SRAIW)
  | .roriw => .RORIW (sh, rr rs1, rr rd)

noncomputable def unaryToSail (op : UOp) (rd rs1 : Reg) : instruction :=
  match op with
  | .clz => .CLZ (rr rs1, rr rd)
  | .clzw => .CLZW (rr rs1, rr rd)
  | .ctz => .CTZ (rr rs1, rr rd)
  | .ctzw => .CTZW (rr rs1, rr rd)
  | .cpop => .CPOP (rr rs1, rr rd)
  | .cpopw => .CPOPW (rr rs1, rr rd)
  | .sextb => .ZBB_EXTOP (rr rs1, rr rd, extop_zbb.SEXTB)
  | .sexth => .ZBB_EXTOP (rr rs1, rr rd, extop_zbb.SEXTH)
  | .orcb => .ORCB (rr rs1, rr rd)
  | .rev8 => .REV8 (rr rs1, rr rd)
  | .brev8 => .BREV8 (rr rs1, rr rd)

set_option hygiene false in
/-- Rewrite `execute_*` into a skeleton with the pure Sail function (`RISCV.SailToRV64`). -/
macro "sail_skeleton" : tactic => `(tactic| first
  | rw [_root_.utype_lui_eq]
  | rw [_root_.utype_auipc_eq]
  | rw [_root_.itype_addi_eq]
  | rw [_root_.itype_slti_eq]
  | rw [_root_.itype_sltiu_eq]
  | rw [_root_.itype_andi_eq]
  | rw [_root_.itype_ori_eq]
  | rw [_root_.itype_xori_eq]
  | rw [_root_.addiw_eq]
  | rw [_root_.shiftiop_slli_eq]
  | rw [_root_.shiftiop_srli_eq]
  | rw [_root_.shiftiop_srai_eq]
  | rw [_root_.rtype_add_eq]
  | rw [_root_.rtype_sub_eq]
  | rw [_root_.rtype_sll_eq]
  | rw [_root_.rtype_slt_eq]
  | rw [_root_.rtype_sltu_eq]
  | rw [_root_.rtype_xor_eq]
  | rw [_root_.rtype_srl_eq]
  | rw [_root_.rtype_sra_eq]
  | rw [_root_.rtype_or_eq]
  | rw [_root_.rtype_and_eq]
  | rw [_root_.shiftiwop_slliw_eq]
  | rw [_root_.shiftiwop_srliw_eq]
  | rw [_root_.shiftiwop_sraiw_eq]
  | rw [_root_.rtypew_add_eq]
  | rw [_root_.rtypew_sub_eq]
  | rw [_root_.rtypew_sllw_eq]
  | rw [_root_.rtypew_srlw_eq]
  | rw [_root_.rtypew_sraw_eq]
  | rw [_root_.rem_unsigned_eq]
  | rw [_root_.rem_signed_eq]
  | rw [_root_.remw_unsigned_eq]
  | rw [_root_.remw_signed_eq]
  | rw [_root_.mulw_eq]
  | rw [_root_.mul_eq]
  | rw [_root_.div_eq]
  | rw [_root_.divw_eq]
  | rw [_root_.zba_rtypeuw_eq]
  | rw [_root_.zba_rtype_eq]
  | rw [_root_.zba_slliuw_eq]
  | rw [_root_.zbb_rtype_eq]
  | rw [_root_.zbb_rtypew_eq]
  | rw [_root_.zbb_extop_eq]
  | rw [_root_.zbb_clz_eq]
  | rw [_root_.zbb_clzw_eq]
  | rw [_root_.zbb_ctz_eq]
  | rw [_root_.zbb_ctzw_eq]
  | rw [_root_.zbb_cpop_eq]
  | rw [_root_.zbb_cpopw_eq]
  | rw [_root_.zbb_orcb_eq]
  | rw [_root_.zbb_rev8_eq]
  | rw [_root_.zbb_roriw_eq]
  | rw [_root_.zbb_rori_eq]
  | rw [_root_.zbs_rtype_eq]
  | rw [_root_.zbs_iop_eq]
  | rw [_root_.zbkb_rtype_eq]
  | rw [_root_.zbkb_packw_eq]
  | rw [_root_.zbkb_brev8_eq]
)

set_option hygiene false in
/-- Close `SailRV64.* = RV64.*` (`RISCV.SailPureToInstructions`). -/
macro "sail_pure" : tactic => `(tactic| first
  | rfl
  | (simp only [RV64.utype_lui_eq])
  | (simp only [RV64.utype_auipc_eq])
  | (simp only [RV64.itype_addi_eq])
  | (simp only [RV64.itype_slti_eq])
  | (simp only [RV64.itype_sltiu_eq])
  | (simp only [RV64.itype_andi_eq])
  | (simp only [RV64.itype_ori_eq])
  | (simp only [RV64.itype_xori_eq])
  | (simp only [RV64.addiw_eq])
  | (simp only [RV64.shiftiop_slli_eq])
  | (simp only [RV64.shiftiop_srli_eq])
  | (simp only [RV64.shiftiop_srai_eq])
  | (simp only [RV64.rtype_add_eq])
  | (simp only [RV64.rtype_sub_eq])
  | (simp only [RV64.rtype_sll_eq])
  | (simp only [RV64.rtype_slt_eq])
  | (simp only [RV64.rtype_sltu_eq])
  | (simp only [RV64.rtype_xor_eq])
  | (simp only [RV64.rtype_srl_eq])
  | (simp only [RV64.rtype_sra_eq])
  | (simp only [RV64.rtype_or_eq])
  | (simp only [RV64.rtype_and_eq])
  | (simp only [RV64.shiftiwop_slliw_eq])
  | (simp only [RV64.shiftiwop_srliw_eq])
  | (simp only [RV64.shiftiwop_sraiw_eq])
  | (simp only [RV64.rtypew_addw_eq])
  | (simp only [RV64.rtypew_subw_eq])
  | (simp only [RV64.rtypew_sllw_eq])
  | (simp only [RV64.rtypew_srlw_eq])
  | (simp only [RV64.rtypew_sraw_eq])
  | (simp only [RV64.rem_eq])
  | (simp only [RV64.remu_eq])
  | (simp only [RV64.remw_eq])
  | (simp only [RV64.remuw_eq])
  | (simp only [RV64.mul_eq])
  | (simp only [RV64.mulh_eq])
  | (simp only [RV64.mulhu_eq])
  | (simp only [RV64.mulhsu_eq])
  | (simp only [RV64.mulw_eq])
  | (simp only [RV64.div_eq])
  | (simp only [RV64.divw_eq])
  | (simp only [RV64.divu_eq])
  | (simp only [RV64.divuw_eq])
  | (simp only [RV64.zba_rtypeuw_adduw])
  | (simp only [RV64.zba_rtypeuw_sh1adduw])
  | (simp only [RV64.zba_rtypeuw_sh2adduw])
  | (simp only [RV64.zba_rtypeuw_sh3adduw])
  | (simp only [RV64.zba_rtypeuw_sh1add])
  | (simp only [RV64.zba_rtype_sh2add])
  | (simp only [RV64.zba_rtype_sh3add])
  | (simp only [RV64.zba_rtypew_slliuw])
  | (simp only [RV64.zbb_rtype_andn_eq])
  | (simp only [RV64.zbb_rtype_orn_eq])
  | (simp only [RV64.zbb_rtype_xorn_eq])
  | (simp only [RV64.zbb_rtype_max_eq])
  | (simp only [RV64.zbb_rtype_maxu_eq])
  | (simp only [RV64.zbb_rtype_min_eq])
  | (simp only [RV64.zbb_rtype_minu_eq])
  | (simp only [RV64.zbb_rtype_rol_eq])
  | (simp only [RV64.zbb_rtype_ror_eq])
  | (simp only [RV64.zbb_rtypew_rolw_eq])
  | (simp only [RV64.zbb_rtypew_rorw_eq])
  | (simp only [RV64.zbb_extop_sextb_eq])
  | (simp only [RV64.zbb_extop_sexth_eq])
  | (simp only [RV64.zbb_extop_zexth_eq])
  | (simp only [RV64.zbb_clz_eq])
  | (simp only [RV64.zbb_clzw_eq])
  | (simp only [RV64.zbb_ctz_eq])
  | (simp only [RV64.zbb_ctzw_eq])
  | (simp only [RV64.Sail])
  | (simp only [RV64.zbb_cpop_eq])
  | (simp only [RV64.zbb_cpopw_eq])
  | (simp only [RV64.zbb_orcb_eq])
  | (simp only [RV64.zbb_rev8_eq])
  | (simp only [RV64.zbb_roriw_eq])
  | (simp only [RV64.zbb_rori_eq])
  | (simp only [RV64.zbs_bclr_eq])
  | (simp only [RV64.zbs_bext_eq])
  | (simp only [RV64.zbs_binv_eq])
  | (simp only [RV64.zbs_bset_eq])
  | (simp only [RV64.zbs_iop_bclri_eq])
  | (simp only [RV64.zbs_iop_bexti_eq])
  | (simp only [RV64.zbs_iop_binvi_eq])
  | (simp only [RV64.zbs_iop_bseti_eq])
  | (simp only [RV64.zbkb_rtype_pack_eq])
  | (simp only [RV64.zbkb_rtype_packh_eq])
  | (simp only [RV64.zbkb_rtype_packw_eq])
  | (simp only [RV64.zbkb_brev8_eq])
  | (simp only [RV64.zicond_czeroeqz_eq])
  | (simp only [RV64.zicond_czeronez_eq])

  | (first | simpa using RV64.div_eq a b | simpa using RV64.div_eq b a)
  | (first | simpa using RV64.divu_eq a b | simpa using RV64.divu_eq b a)
  | (first | simpa using RV64.divw_eq a b | simpa using RV64.divw_eq b a)
  | (first | simpa using RV64.divuw_eq a b | simpa using RV64.divuw_eq b a)
  | (first | simpa using RV64.remw_eq a b | simpa using RV64.remw_eq b a)
  | (first | simpa using RV64.remuw_eq a b | simpa using RV64.remuw_eq b a))

theorem execute_op (op : ROp) (rd rs1 rs2 : Reg) {s : State} {σ : SState} (h : R s σ) :
    execute (opToSail op rd rs1 rs2) σ
      = skeleton_binary (rr rs2) (rr rs1) (rr rd) (fun a b => evalOp op a b) σ := by
  cases op
  case czeroeqz | czeronez =>
    delta execute; dsimp only [opToSail]
    have hr : (rX_bits (rr rs1)).run σ = .ok (rX_pure σ (rr rs1)) σ := by
      simp [EStateM.run, rX_pure, h.rX]
    have := _root_.zicond_rtype_eq (op := zicondop.CZERO_EQZ) (rr rs2) (rr rs1) (rr rd) σ hr
    have := _root_.zicond_rtype_eq (op := zicondop.CZERO_NEZ) (rr rs2) (rr rs1) (rr rd) σ hr
    simp only [EStateM.run] at *
    first | rw [‹execute_ZICOND_RTYPE _ _ _ zicondop.CZERO_EQZ σ = _›]
          | rw [‹execute_ZICOND_RTYPE _ _ _ zicondop.CZERO_NEZ σ = _›]
    refine congrFun (skeleton_binary_congr fun a b => ?_) σ
    simp only [evalOp]; sail_pure
  all_goals
    delta execute; dsimp only [opToSail]
    sail_skeleton
    refine congrFun (skeleton_binary_congr fun a b => ?_) σ
    simp only [evalOp]; sail_pure

theorem op_regStep (op : ROp) (rd rs1 rs2 : Reg) :
    RegStep (opToSail op rd rs1 rs2) (fun s => s.setX rd (evalOp op (s.getX rs1) (s.getX rs2))) := by
  intro s σ h
  exact ⟨_, _, (execute_op op rd rs1 rs2 h).trans (skeleton_binary_R h rs2 rs1 rd _), h.setX _ _⟩

/-- `RV64.zbb_rori_eq` (in `RISCV.SailPureToInstructions`) only covers rotate amounts below 32
(`shamt : BitVec 5`); RV64 `rori` takes a 6-bit amount, so we prove the full version here. -/
theorem zbb_rori_eq6 (shamt : BitVec 6) (rs1_val : BitVec 64) :
    SailRV64.zbb_rori shamt rs1_val = RV64.rori shamt rs1_val := by
  have hlt : shamt.toNat < 64 := shamt.isLt
  simp only [SailRV64.zbb_rori, LeanRV64D.Functions.rotate_bits_right, LeanRV64D.Functions.rotater,
    Sail.BitVec.toNatInt, LeanRV64D.Functions.log2_xlen, Int.cast_ofNat_Int,
    Int.reduceSub, Int.reduceToNat, Nat.sub_zero, Nat.reduceAdd, Sail.BitVec.extractLsb,
    BitVec.extractLsb_toNat, BitVec.toNat_setWidth, Nat.reducePow, Nat.shiftRight_zero,
    Nat.dvd_refl, Nat.mod_mod_of_dvd, Int.ofNat_eq_natCast, Int.natCast_emod,
    RV64.rori, BitVec.ushiftRight_eq', BitVec.ofNat_eq_ofNat, BitVec.shiftLeft_eq',
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reduceMod]
  rw [show (↑shamt.toNat % (64 : Int)).toNat = shamt.toNat from by omega,
      show ((64 : Int) - (↑shamt.toNat : Int)) = ((64 - shamt.toNat : Nat) : Int) from by omega,
      show ∀ (x : BitVec 64) (m : Nat), x <<< (↑m : Int) = x <<< m from fun _ _ => rfl]
  by_cases h0 : shamt.toNat = 0
  · simp [h0]
  · rw [show (64 - shamt.toNat + 0) % 64 = 64 - shamt.toNat from by omega]

set_option hygiene false in
/-- Extra cases for `sail_pure` that need lemmas proven in this file. -/
macro "sail_pure1" : tactic => `(tactic| first
  | (simp only [zbb_rori_eq6]))

theorem execute_opImm (op : IOp) (rd rs1 : Reg) (imm : BitVec 12) {s : State} {σ : SState} (_h : R s σ) :
    execute (opImmToSail op rd rs1 imm) σ
      = skeleton_unary (rr rs1) (rr rd) (fun a => evalOpImm op imm a) σ := by
  cases op <;>
  · delta execute; dsimp only [opImmToSail]
    sail_skeleton
    refine congrFun (skeleton_unary_congr fun a => ?_) σ
    simp only [evalOpImm]; first | sail_pure | sail_pure1

theorem opImm_regStep (op : IOp) (rd rs1 : Reg) (imm : BitVec 12) :
    RegStep (opImmToSail op rd rs1 imm) (fun s => s.setX rd (evalOpImm op imm (s.getX rs1))) := by
  intro s σ h
  exact ⟨_, _, (execute_opImm op rd rs1 imm h).trans (skeleton_unary_R h rs1 rd _), h.setX _ _⟩

theorem execute_shiftImm (op : ShOp) (rd rs1 : Reg) (sh : BitVec 6) {s : State} {σ : SState} (_h : R s σ) :
    execute (shiftImmToSail op rd rs1 sh) σ
      = skeleton_unary (rr rs1) (rr rd) (fun a => evalShift op sh a) σ := by
  cases op <;>
  · delta execute; dsimp only [shiftImmToSail]
    sail_skeleton
    refine congrFun (skeleton_unary_congr fun a => ?_) σ
    simp only [evalShift]; first | sail_pure | sail_pure1

theorem shiftImm_regStep (op : ShOp) (rd rs1 : Reg) (sh : BitVec 6) :
    RegStep (shiftImmToSail op rd rs1 sh) (fun s => s.setX rd (evalShift op sh (s.getX rs1))) := by
  intro s σ h
  exact ⟨_, _, (execute_shiftImm op rd rs1 sh h).trans (skeleton_unary_R h rs1 rd _), h.setX _ _⟩

theorem execute_shiftImmW (op : ShWOp) (rd rs1 : Reg) (sh : BitVec 5) {s : State} {σ : SState} (_h : R s σ) :
    execute (shiftImmWToSail op rd rs1 sh) σ
      = skeleton_unary (rr rs1) (rr rd) (fun a => evalShiftW op sh a) σ := by
  cases op <;>
  · delta execute; dsimp only [shiftImmWToSail]
    sail_skeleton
    refine congrFun (skeleton_unary_congr fun a => ?_) σ
    simp only [evalShiftW]; first | sail_pure | sail_pure1

theorem shiftImmW_regStep (op : ShWOp) (rd rs1 : Reg) (sh : BitVec 5) :
    RegStep (shiftImmWToSail op rd rs1 sh) (fun s => s.setX rd (evalShiftW op sh (s.getX rs1))) := by
  intro s σ h
  exact ⟨_, _, (execute_shiftImmW op rd rs1 sh h).trans (skeleton_unary_R h rs1 rd _), h.setX _ _⟩

theorem execute_unary (op : UOp) (rd rs1 : Reg) {s : State} {σ : SState} (_h : R s σ) :
    execute (unaryToSail op rd rs1) σ
      = skeleton_unary (rr rs1) (rr rd) (fun a => evalUnary op a) σ := by
  cases op <;>
  · delta execute; dsimp only [unaryToSail]
    sail_skeleton
    refine congrFun (skeleton_unary_congr fun a => ?_) σ
    simp only [evalUnary]; first | sail_pure | sail_pure1

theorem unary_regStep (op : UOp) (rd rs1 : Reg) :
    RegStep (unaryToSail op rd rs1) (fun s => s.setX rd (evalUnary op (s.getX rs1))) := by
  intro s σ h
  exact ⟨_, _, (execute_unary op rd rs1 h).trans (skeleton_unary_R h rs1 rd _), h.setX _ _⟩

theorem lui_regStep (rd : Reg) (imm : BitVec 20) :
    RegStep (.UTYPE (imm, rr rd, uop.LUI)) (fun s => s.setX rd (RV64.lui imm)) := by
  intro s σ h
  refine ⟨_, _, ?_, h.setX rd (RV64.lui imm)⟩
  delta execute; dsimp only
  rw [_root_.utype_lui_eq]
  simp [skeleton_utype_lui, bind, EStateM.bind, wX_bits_eq, pure, EStateM.pure,
    RV64.utype_lui_eq]

theorem auipc_regStep (rd : Reg) (imm : BitVec 20) :
    RegStep (.UTYPE (imm, rr rd, uop.AUIPC)) (fun s => s.setX rd (RV64.auipc imm s.pc)) := by
  intro s σ h
  refine ⟨_, _, ?_, h.setX rd (RV64.auipc imm s.pc)⟩
  delta execute; dsimp only
  rw [_root_.utype_auipc_eq]
  simp [skeleton_utype_auipc, bind, EStateM.bind, wX_bits_eq, pure, EStateM.pure,
    RV64.utype_auipc_eq, get_arch_pc, readReg_of_get h.pc]

theorem SameCfg.trans {σ σ1 σ2 : SState} (h1 : SameCfg σ σ1) (h2 : SameCfg σ1 σ2) :
    SameCfg σ σ2 := fun reg a b c => (h2 reg a b c).trans (h1 reg a b c)

/-! ## Control flow -/

theorem jump_to_ok {σ : SState} (h : Env σ) (t : BitVec 64) (ht : t.getLsbD 0 = false) :
    jump_to t σ = .ok RETIRE_SUCCESS { σ with regs := σ.regs.insert nextPC t } := by
  have h1 : Sail.BitVec.access t 0 = 0#1 := by
    simp only [Sail.BitVec.access]; rw [show t[0]! = t.getLsbD 0 from rfl, ht]; rfl
  simp only [jump_to, LeanRV64D.SailME.run, PreSail.PreSailME.run, ext_control_check_pc,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run,
    ExceptT.pure, ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.assert,
    PreSail.assert, h1, h.zca, EStateM.map, Functor.map]
  simp [EStateM.pure, EStateM.map, ExceptT.bindCont, EStateM.bind, h.zca, set_next_pc,
    LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, RETIRE_SUCCESS, LeanRV64D.Functions.not]

theorem even_target (pc : BitVec 64) {w : Nat} (off : BitVec w) (h1 : pc.getLsbD 0 = false)
    (h2 : off.getLsbD 0 = false) : (pc + off.signExtend 64).getLsbD 0 = false := by
  have : (off.signExtend 64).getLsbD 0 = false := by
    rcases w with _ | w
    · rw [BitVec.of_length_zero (x := off)]; simp
    · rw [BitVec.getLsbD_signExtend]; simp_all
  rw [BitVec.getLsbD_add (by decide), h1, this]; simp

theorem update0 (t : BitVec 64) : Sail.BitVec.update t 0 0#1 = t &&& ~~~1#64 := by
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange']
  bv_decide

theorem jal_spec (rd : Reg) (off : BitVec 21) (len : Int) :
    ExecSpec (.JAL (off, rr rd)) len (fun s => s.pc.getLsbD 0 = false ∧ off.getLsbD 0 = false)
      (fun s => s.setX rd (s.pc + BitVec.ofInt 64 len))
      (fun s => some (s.pc + off.signExtend 64)) := by
  intro s σ ⟨hpc, hoff⟩ h he hn
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (s.pc + off.signExtend 64) }
  have h1 : R s σ1 := h.insert_other rfl (by decide) _
  refine ⟨xwrite rd (Sail.BitVec.addInt s.pc len) σ1, ?_, ?_,
    SameCfg.trans (SameCfg.insert_nextPC σ _) (SameCfg.xwrite _ _ _), by simp [xwrite_mem, σ1], ?_⟩
  · delta execute; dsimp only
    simp [execute_JAL, get_next_pc, bind, EStateM.bind, readReg_of_get hn, readReg_of_get h.pc,
      sign_extend, Sail.BitVec.signExtend, jump_to_ok he _ (even_target _ _ hpc hoff), wX_bits_eq,
      pure, EStateM.pure, RETIRE_SUCCESS, σ1]
  · simpa [Sail.BitVec.addInt] using h1.setX rd (Sail.BitVec.addInt s.pc len)
  · rw [xwrite_get_nextPC]; simp [σ1]

theorem jalr_spec (rd rs1 : Reg) (imm : BitVec 12) (len : Int) :
    ExecSpec (.JALR (imm, rr rs1, rr rd)) len (fun _ => True)
      (fun s => s.setX rd (s.pc + BitVec.ofInt 64 len))
      (fun s => some ((s.getX rs1 + imm.signExtend 64) &&& ~~~1#64)) := by
  intro s σ _ h he hn
  let t := (s.getX rs1 + imm.signExtend 64) &&& ~~~1#64
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC t }
  have h1 : R s σ1 := h.insert_other rfl (by decide) _
  have ht : t.getLsbD 0 = false := by simp [t]
  refine ⟨xwrite rd (Sail.BitVec.addInt s.pc len) σ1, ?_, ?_,
    SameCfg.trans (SameCfg.insert_nextPC σ _) (SameCfg.xwrite _ _ _), by simp [xwrite_mem, σ1], ?_⟩
  · have hj := jump_to_ok he t ht
    simp only [t] at hj
    simp only [BitVec.reduceNot] at hj
    delta execute; dsimp only
    simp [execute_JALR, update_elp_state, he.nolp, get_next_pc, bind, EStateM.bind,
      readReg_of_get hn, h.rX, sign_extend, Sail.BitVec.signExtend, update0, hj,
      wX_bits_eq, pure, EStateM.pure, RETIRE_SUCCESS, σ1, t]
  · simpa [Sail.BitVec.addInt] using h1.setX rd (Sail.BitVec.addInt s.pc len)
  · rw [xwrite_get_nextPC]; simp [σ1, t]

def brToSail : BrOp → bop
  | .beq => bop.BEQ | .bne => bop.BNE | .blt => bop.BLT | .bge => bop.BGE
  | .bltu => bop.BLTU | .bgeu => bop.BGEU

theorem execute_branch (op : BrOp) (rs1 rs2 : Reg) (off : BitVec 13) {s : State} {σ : SState}
    (h : R s σ) :
    execute (.BTYPE (off, rr rs2, rr rs1, brToSail op)) σ =
      if evalBranch op (s.getX rs1) (s.getX rs2) then jump_to (s.pc + off.signExtend 64) σ
      else .ok RETIRE_SUCCESS σ := by
  delta execute; dsimp only
  cases op <;>
  · simp only [execute_BTYPE, brToSail, bind, EStateM.bind, h.rX, pure, EStateM.pure,
      LeanRV64D.readReg, readReg_of_get h.pc, sign_extend, Sail.BitVec.signExtend]
    simp [evalBranch, zopz0zI_s, zopz0zKzJ_s, zopz0zI_u, zopz0zKzJ_u, BitVec.slt, BitVec.ult,
      readReg_of_get h.pc, Sail.BitVec.toNatInt]
    split <;> simp [EStateM.bind, preReadReg_of_get h.pc, EStateM.pure]

theorem branch_spec (op : BrOp) (rs1 rs2 : Reg) (off : BitVec 13) (len : Int) :
    ExecSpec (.BTYPE (off, rr rs2, rr rs1, brToSail op)) len
      (fun s => s.pc.getLsbD 0 = false ∧ off.getLsbD 0 = false) (fun s => s)
      (fun s => if evalBranch op (s.getX rs1) (s.getX rs2) then some (s.pc + off.signExtend 64)
        else none) := by
  intro s σ ⟨hpc, hoff⟩ h he hn
  rw [execute_branch op rs1 rs2 off h]
  by_cases hb : evalBranch op (s.getX rs1) (s.getX rs2) = true
  · simp only [hb, ↓reduceIte, jump_to_ok he _ (even_target _ _ hpc hoff)]
    exact ⟨_, rfl, h.insert_other rfl (by decide) _, SameCfg.insert_nextPC σ _, rfl, by simp⟩
  · simp only [hb, ↓reduceIte, Bool.false_eq_true]
    exact ⟨_, rfl, h, fun _ _ _ _ => rfl, rfl, by simp [hn]⟩

/-! ## Instruction-level refinement -/

/-- The Sail instruction a user-model instruction corresponds to, for the instruction shapes whose
refinement is proven so far; `none` otherwise. -/
noncomputable def toSail : Instr → Option instruction
  | .lui rd imm => some (.UTYPE (imm, rr rd, uop.LUI))
  | .auipc rd imm => some (.UTYPE (imm, rr rd, uop.AUIPC))
  | .jal rd off => some (.JAL (off, rr rd))
  | .jalr rd rs1 imm => some (.JALR (imm, rr rs1, rr rd))
  | .branch op rs1 rs2 off => some (.BTYPE (off, rr rs2, rr rs1, brToSail op))
  | .opImm op rd rs1 imm => some (opImmToSail op rd rs1 imm)
  | .shiftImm op rd rs1 sh => some (shiftImmToSail op rd rs1 sh)
  | .shiftImmW op rd rs1 sh => some (shiftImmWToSail op rd rs1 sh)
  | .op op rd rs1 rs2 => some (opToSail op rd rs1 rs2)
  | .unary op rd rs1 => some (unaryToSail op rd rs1)
  | _ => none

/-- Jump and branch offsets are even (always true of decoded instructions). -/
def EvenOffsets : Instr → Prop
  | .jal _ off => off.getLsbD 0 = false
  | .branch _ _ _ off => off.getLsbD 0 = false
  | _ => True

/-- **Step refinement.** If the user model executes a covered instruction `i` (of byte length `len`)
from `s` to `s'`, then Sail's execute phase for the corresponding instruction, started in any Sail
state `σ` that is related to `s` and satisfies `Env`, retires successfully in a state related to
`s'` that still satisfies `Env`. Memory is untouched on both sides. -/
theorem exec_refines {i : Instr} {ins : instruction} (hi : toSail i = some ins)
    (hwf : EvenOffsets i) (len : Int) {s s' : State} {σ : SState} (hpc : s.pc.getLsbD 0 = false)
    (h : R s σ) (he : Env σ) (hs : exec i (BitVec.ofInt 64 len) s = .ok s') :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ Env σ' ∧ σ'.mem = σ.mem ∧
      s'.mem = s.mem ∧ SameCfg σ σ' ∧ sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  have setX_pc : ∀ (s : State) r v, (s.setX r v).pc = s.pc := by
    intro s r v; unfold State.setX; split <;> rfl
  have setX_mem : ∀ (s : State) r v, (s.setX r v).mem = s.mem := by
    intro s r v; unfold State.setX; split <;> rfl
  have reg {ins f} (hst : RegStep ins f) (hf : ∀ s, (f s).pc = s.pc)
      (hm : ∀ s, (f s).mem = s.mem) :
      ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R ((f s).next (BitVec.ofInt 64 len)) σ' ∧
        Env σ' ∧ σ'.mem = σ.mem ∧ ((f s).next (BitVec.ofInt 64 len)).mem = s.mem ∧ SameCfg σ σ' ∧
        sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := sailExecute_spec (hst.spec len) trivial h he
    exact ⟨σ', h1, by simpa [State.next, hf] using h2, h3, h4, by simp [State.next, hm], h5, h6⟩
  cases i <;> simp only [toSail, reduceCtorEq, Option.some.injEq] at hi <;> subst hi <;>
    simp only [exec] at hs
  case lui rd imm =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    exact reg (lui_regStep rd imm) (fun _ => setX_pc ..) (fun _ => setX_mem ..)
  case auipc rd imm =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    exact reg (auipc_regStep rd imm) (fun _ => setX_pc ..) (fun _ => setX_mem ..)
  case opImm op rd rs1 imm =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    exact reg (opImm_regStep op rd rs1 imm) (fun _ => setX_pc ..) (fun _ => setX_mem ..)
  case shiftImm op rd rs1 sh =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    exact reg (shiftImm_regStep op rd rs1 sh) (fun _ => setX_pc ..) (fun _ => setX_mem ..)
  case shiftImmW op rd rs1 sh =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    exact reg (shiftImmW_regStep op rd rs1 sh) (fun _ => setX_pc ..) (fun _ => setX_mem ..)
  case op op rd rs1 rs2 =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    exact reg (op_regStep op rd rs1 rs2) (fun _ => setX_pc ..) (fun _ => setX_mem ..)
  case unary op rd rs1 =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    exact reg (unary_regStep op rd rs1) (fun _ => setX_pc ..) (fun _ => setX_mem ..)
  case jal rd off =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ :=
      sailExecute_spec (jal_spec rd off len) ⟨hpc, hwf⟩ h he
    exact ⟨σ', h1, by simpa using h2, h3, h4, by simp [setX_mem], h5, h6⟩
  case jalr rd rs1 imm =>
    simp only [pure, Except.pure, Except.ok.injEq] at hs; subst hs
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ :=
      sailExecute_spec (jalr_spec rd rs1 imm len) trivial h he
    exact ⟨σ', h1, by simpa using h2, h3, h4, by simp [setX_mem], h5, h6⟩
  case branch op rs1 rs2 off =>
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ :=
      sailExecute_spec (branch_spec op rs1 rs2 off len) ⟨hpc, hwf⟩ h he
    refine ⟨σ', h1, ?_, h3, h4, ?_, h5, h6⟩ <;>
    · by_cases hb : evalBranch op (s.getX rs1) (s.getX rs2) = true <;>
        simp only [hb, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.false_eq_true] at hs h2 <;>
        subst hs <;> first | exact h2 | rfl | simpa [State.next] using h2

end RV64.User.SailRefine
