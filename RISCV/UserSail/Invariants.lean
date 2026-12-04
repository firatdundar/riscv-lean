import RISCV.UserSail.Program

/-!
# Run invariants: even `pc`, even jump/branch offsets

The per-step preconditions "`pc` is even" and `EvenOffsets i` of `InsPre` are not assumptions about
the program: they are invariants of the user model.

* `decode32_evenOffsets` / `decode16_evenOffsets`: every decoded `jal`/branch has an even offset
  (for **all** words, by the decoders' immediate construction).
* `step_pc_even`: a successful user step from an even `pc` lands on an even `pc`.
* `run_refines_inv`: `run_refines_dec` asking for the even `pc` only at `s₀`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

theorem testBit_shl_zero (a k : Nat) (hk : 0 < k) : (a <<< k).testBit 0 = false := by
  simp; omega

set_option hygiene false in
/-- Simp set that refutes `… = some i` for decoder branches that cannot produce `i`. -/
macro "dec_refute" : tactic => `(tactic| (try simp only [reduceCtorEq,
  Option.some.injEq, Instr.jal.injEq, Instr.branch.injEq] at h))

/-- Closes `(BitVec.ofNat n (… <<< k ||| …)).getLsbD 0 = false` (all shifts positive). -/
macro "lsb_zero" : tactic => `(tactic|
  (rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit_or, Nat.testBit_shiftLeft]; simp))

open Lean Elab Tactic Meta in
/-- If the hypothesis `h` is an existential `∃ a, _ ∧ h'`, replace it by `h'`. -/
elab "peel_ex" : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `h | return
  let t ← instantiateMVars d.type
  if t.isAppOfArity ``Exists 2 then
    let hid := mkIdent `h
    evalTactic (← `(tactic| obtain ⟨_, -, $hid:ident⟩ := $hid:ident))

set_option hygiene false in
/-- Peel the decoder's `match`/`if`/`Option.bind` layers in `h : … = some i`, refuting the branches
that cannot produce `i`. -/
macro "dec_peel" : tactic => `(tactic| (
  all_goals (repeat' split at h)
  all_goals dec_refute
  all_goals (try simp only [bind, decodeOpFp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h)
  all_goals peel_ex
  all_goals (repeat' split at h)
  all_goals dec_refute
  all_goals (try simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h)
  all_goals peel_ex
  all_goals (repeat' split at h)
  all_goals dec_refute))

theorem decode32_evenOffsets {w : BitVec 32} {i : Instr} (h : decode32 w = some i) :
    EvenOffsets i := by
  cases i with
  | jal rd off =>
    show off.getLsbD 0 = false
    unfold decode32 at h
    simp only at h
    split at h
    dec_peel
    all_goals (obtain ⟨-, rfl⟩ := h; lsb_zero)
  | branch op r1 r2 off =>
    show off.getLsbD 0 = false
    unfold decode32 at h
    simp only at h
    split at h
    dec_peel
    all_goals (obtain ⟨-, -, -, rfl⟩ := h; lsb_zero)
  | _ => trivial

theorem sext_lsb {n w : Nat} (hn : 0 < n) (hw : 0 < w) (v : Nat) :
    (sext n w v).getLsbD 0 = (BitVec.ofNat n v).getLsbD 0 := by
  unfold sext; rw [BitVec.getLsbD_signExtend]; simp [hn, hw]

theorem decode16_evenOffsets {hw : BitVec 16} {i : Instr} (h : decode16 hw = some i) :
    EvenOffsets i := by
  cases i with
  | jal rd off =>
    show off.getLsbD 0 = false
    unfold decode16 at h
    simp only at h
    split at h
    dec_peel
    all_goals (obtain ⟨-, rfl⟩ := h; rw [sext_lsb (by decide) (by decide)]; lsb_zero)
  | branch op r1 r2 off =>
    show off.getLsbD 0 = false
    unfold decode16 at h
    simp only at h
    split at h
    dec_peel
    all_goals (obtain ⟨-, -, -, rfl⟩ := h; rw [sext_lsb (by decide) (by decide)]; lsb_zero)
  | _ => trivial

/-! ## `pc` parity across a user step -/

section pc
variable (s : State)
@[simp] theorem pc_setX' (r : BitVec 5) (v : BitVec 64) : (s.setX r v).pc = s.pc := by
  unfold State.setX; split <;> rfl
@[simp] theorem pc_next' (len : BitVec 64) : (s.next len).pc = s.pc + len := rfl
@[simp] theorem pc_setF (r : BitVec 5) (v : BitVec 64) : (s.setF r v).pc = s.pc := rfl
@[simp] theorem pc_raise (f : BitVec 5) : (s.raise f).pc = s.pc := rfl
@[simp] theorem pc_write8 (a : BitVec 64) (v : BitVec 8) : (s.write8 a v).pc = s.pc := rfl
@[simp] theorem pc_write16 (a : BitVec 64) (v : BitVec 16) : (s.write16 a v).pc = s.pc := by
  simp [State.write16]
@[simp] theorem pc_write32 (a : BitVec 64) (v : BitVec 32) : (s.write32 a v).pc = s.pc := by
  simp [State.write32]
@[simp] theorem pc_write64 (a : BitVec 64) (v : BitVec 64) : (s.write64 a v).pc = s.pc := by
  simp [State.write64]
@[simp] theorem pc_storeValue (op : StOp) (a v : BitVec 64) : (storeValue s op a v).pc = s.pc := by
  cases op <;> simp [storeValue]
@[simp] theorem pc_csrWrite (c : BitVec 12) (v : BitVec 64) : (csrWrite s c v).pc = s.pc := by
  unfold csrWrite; split <;> rfl
@[simp] theorem pc_fpResult (rd : Reg) (r : BitVec 5 × BitVec 64) : (s.fpResult rd r).pc = s.pc := rfl
end pc

theorem lsb_add {a b : BitVec 64} (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false) :
    (a + b).getLsbD 0 = false := by bv_decide

theorem lsb_sext {n : Nat} (hn : 0 < n) {x : BitVec n} (h : x.getLsbD 0 = false) :
    (x.signExtend 64).getLsbD 0 = false := by
  have h' : x[0]'hn = false := by rw [← BitVec.getLsbD_eq_getElem]; exact h
  rw [BitVec.getLsbD_signExtend]; simp [hn, h']

theorem lsb_clear (x : BitVec 64) : (x &&& ~~~1#64).getLsbD 0 = false := by bv_decide

/-- A successful `exec` of an instruction with even offsets, from an even `pc` and with even
length, lands on an even `pc`. -/
theorem exec_pc_even {i : Instr} {len : BitVec 64} {s s' : State} (hi : EvenOffsets i)
    (hpc : s.pc.getLsbD 0 = false) (hl : len.getLsbD 0 = false) (h : exec i len s = .ok s') :
    s'.pc.getLsbD 0 = false := by
  cases i <;> simp only [exec] at h
  all_goals (repeat' split at h)
  all_goals (try simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    reduceCtorEq, Except.ok.injEq] at h)
  all_goals (try subst h)
  all_goals (try simp only [pc_setX', pc_next', pc_setF, pc_raise, pc_write32, pc_write64,
    pc_storeValue, pc_csrWrite, pc_fpResult])
  all_goals first
    | exact lsb_add hpc hl
    | exact lsb_add hpc (lsb_sext (by decide) hi)
    | exact lsb_clear _

theorem fetch_evenOffsets {s : State} {i : Instr} {len : BitVec 64}
    (h : RV64.User.fetch s = some (i, len)) : EvenOffsets i ∧ len.getLsbD 0 = false := by
  have hf := user_fetch h
  cases hc : isRVC (s.read16 s.pc)
  · obtain ⟨hd, rfl⟩ := hf.2 hc; exact ⟨decode32_evenOffsets hd, by decide⟩
  · obtain ⟨hd, rfl⟩ := hf.1 hc; exact ⟨decode16_evenOffsets hd, by decide⟩

/-- Every user step keeps the `pc` even. -/
theorem step_pc_even {s s' : State} (hpc : s.pc.getLsbD 0 = false)
    (h : RV64.User.step s = .ok s') : s'.pc.getLsbD 0 = false := by
  unfold RV64.User.step at h
  cases hf : RV64.User.fetch s with
  | none => rw [hf] at h; cases h
  | some p =>
    obtain ⟨i, len⟩ := p
    rw [hf] at h
    obtain ⟨he, hl⟩ := fetch_evenOffsets hf
    exact exec_pc_even he hpc hl h

/-- Every state a run from an even `pc` reaches has an even `pc`. -/
theorem reach_pc_even {s₀ s : State} (h0 : s₀.pc.getLsbD 0 = false) (hr : Reach s₀ s) :
    s.pc.getLsbD 0 = false := by
  induction hr with
  | refl => exact h0
  | step _ hs ih => exact step_pc_even ih hs

/-! ## Step precondition without the invariant parts -/

/-- `StepPre` minus what the invariants provide (even `pc`, even offsets): fetch access, the
instruction's memory-access conditions, and the decode/refinement facts. -/
structure StepPreM (E : SState → Prop) (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Prop where
  fetch : FetchOk dom s σ
  ins : ∀ i len, RV64.User.fetch s = some (i, len) →
    (MemOk dom s σ i ∧ AmoOk dom s σ i) ∧ ∃ D X, SailDecodes E s D ∧ Runs D X ∧ InsRefines i X

theorem StepPreM.toStepPre {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    (h : StepPreM E dom s σ) (hpc : s.pc.getLsbD 0 = false) : StepPre E dom s σ where
  fetch := h.fetch
  ins i len hi :=
    let ⟨⟨hm, ha⟩, rest⟩ := h.ins i len hi
    ⟨⟨hpc, (fetch_evenOffsets hi).1, hm, ha⟩, rest⟩

theorem stepPreM_of_cert32 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = false)
    (hc : Cert32 (fun _ => none) (s.read16 (s.pc + 2) ++ s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : MemOk dom s σ i ∧ AmoOk dom s σ i) : StepPreM DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).2 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runs hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

theorem stepPreM_of_cert16 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = true)
    (hc : Cert16 (fun _ => none) (s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : MemOk dom s σ i ∧ AmoOk dom s σ i) : StepPreM DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).1 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runs hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

/-- **Whole-run refinement, invariant form.** As `run_refines_dec`, but the even `pc` is required
only of the initial state; even offsets are never required (both are invariants). -/
theorem run_refines_inv {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n k : Nat)
    (hinv : Inv DecEnv dom s₀ σ₀) (h0 : s₀.pc.getLsbD 0 = false)
    (hpre : ∀ s, Reach s₀ s → StepPreM DecEnv dom s σ₀) :
    ∃ σ, sailRun (RV64.User.run n s₀).2.1 k σ₀ = .ok () σ ∧
      Inv DecEnv dom (RV64.User.run n s₀).1 σ ∧ StepCfg σ₀ σ :=
  run_refines_dec n k hinv fun s hr => (hpre s hr).toStepPre (reach_pc_even h0 hr)

end RV64.User.SailRefine
