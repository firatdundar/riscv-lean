import RISCV.UserSail.Program
import RISCV.UserSail.FPStep

/-!
# Whole programs with floating point: decode certificates + FP step/run refinement

The FP counterpart of `Program`: decode certificates `Cert32`/`Cert16` with the floating-point map
`toSailFPAll` (F/D register instructions, FP CSRs, FP loads/stores) discharge `StepPreFP`, and
`run_refines_fp_dec` is `run_refines_fp` with the decode environment `DecEnv`.

Like `FP`, this file needs Sail patched with `deaxiomatize_sail.py --shared --fix-flen`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

/-- The Sail instruction of a floating-point user instruction: register ops and FP CSRs
(`toSailFP`), then FP loads/stores (`toSailFPMem`). -/
noncomputable def toSailFPAll (i : Instr) : Option instruction :=
  (toSailFP i).orElse fun _ => toSailFPMem i

theorem toSailFPAll_cases {i : Instr} {X : instruction} (h : toSailFPAll i = some X) :
    toSailFP i = some X ∨ toSailFPMem i = some X := by
  unfold toSailFPAll at h
  cases hf : toSailFP i with
  | none => rw [hf] at h; exact Or.inr h
  | some Y => rw [hf] at h; exact Or.inl h

/-- `DecEnv` is stable under the FP step frame: `cur_privilege`, `misa` and `mseccfg` are unchanged,
and `mstatus.FS` stays `≠ Off` (an FP step at most marks it `Dirty`). -/
theorem DecEnv.stepCfgFP {σ σ' : SState} (h : DecEnv σ) (hf : StepCfgFP σ σ') : DecEnv σ' :=
  h.frame (fpcfg hf) (fpcfg hf) (fpcfg hf) (fun ms h1 h2 => by
    rcases hf.2 ms h1 with h' | h'
    · exact ⟨ms, h', h2⟩
    · exact ⟨mstDirty ms, h', mstDirty_FS ms⟩)

theorem insRefinesFP_of_fails {i : Instr} (X : instruction)
    (h : ∀ s len, ∃ e, exec i len s = .error e) : InsRefinesFP i X := by
  intro len dom s s' σ _ _ _ _ _ _ _ hs
  obtain ⟨e, he⟩ := h s (BitVec.ofInt 64 len)
  rw [he] at hs; cases hs

theorem MatchesBase.insRefinesFP (hres : ResvNop) {i : Instr} {X : instruction}
    (h : MatchesBase toSailFPAll i X) : InsRefinesFP i X := by
  cases h with
  | core h => exact insRefinesFP_of hres (Or.inl (Or.inl h))
  | mem h => exact insRefinesFP_of hres (Or.inl (Or.inr (Or.inl h)))
  | amo aq rl h => exact insRefinesFP_of hres (Or.inl (Or.inr (Or.inr (Or.inl ⟨aq, rl, h⟩))))
  | fp h =>
    rcases toSailFPAll_cases h with h | h
    · exact insRefinesFP_fp h
    · exact insRefinesFP_fpmem h
  | nop hi hn =>
    refine (insRefines_of_nop hi hn).toFP fun len s s' hs => ?_
    rw [hi] at hs; cases hs; exact ⟨rfl, rfl, rfl⟩
  | ecall => exact insRefinesFP_of_fails _ fun _ _ => ⟨_, rfl⟩
  | ebreak => exact insRefinesFP_of_fails _ fun _ _ => ⟨_, rfl⟩
  | reg hX hi =>
    refine (insRefines_of_reg hX hi).toFP fun len s s' hs => ?_
    rw [hi] at hs; cases hs
    refine ⟨?_, ?_, ?_⟩ <;> simp only [State.next, State.setX] <;> split <;> rfl
  | prefetch hi =>
    refine (insRefines_of_prefetch hi).toFP fun len s s' hs => ?_
    rw [hi] at hs; cases hs; exact ⟨rfl, rfl, rfl⟩
  | fails h => exact insRefinesFP_of_fails _ h

theorem Matches.runsFP (hres : ResvNop) {i : Instr} {D : instruction}
    (h : Matches toSailFPAll i D) : ∃ X, Runs D X ∧ InsRefinesFP i X := by
  cases h with
  | base h => exact ⟨D, Or.inl rfl, h.insRefinesFP hres⟩
  | expand he h => exact ⟨_, Or.inr he, h.insRefinesFP hres⟩

/-- A certificate for the 32-bit word at `pc` discharges the FP step precondition. -/
theorem stepPreFP_of_cert32 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = false)
    (hc : Cert32 toSailFPAll (s.read16 (s.pc + 2) ++ s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : InsPreFP dom s σ i) : StepPreFP DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).2 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runsFP hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

/-- A certificate for the 16-bit (compressed) parcel at `pc` discharges the FP step precondition. -/
theorem stepPreFP_of_cert16 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = true)
    (hc : Cert16 toSailFPAll (s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : InsPreFP dom s σ i) : StepPreFP DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).1 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runsFP hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

/-- **Whole-run refinement with floating point.** If Sail starts in a state related to `s₀`
(integer and FP registers, `fcsr`, memory on `dom`) satisfying `InvFP` with the decode environment,
and every state the user run can reach satisfies the FP step precondition (discharged per
instruction word by `stepPreFP_of_cert32/16` + `decode_cert`), then Sail performs exactly as many
`try_step`s as the user run executes instructions and ends related to the user's final state. -/
theorem run_refines_fp_dec {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n k : Nat)
    (hinv : InvFP DecEnv dom s₀ σ₀) (hpre : ∀ s, Reach s₀ s → StepPreFP DecEnv dom s σ₀) :
    ∃ σ, sailRun (RV64.User.run n s₀).2.1 k σ₀ = .ok () σ ∧
      InvFP DecEnv dom (RV64.User.run n s₀).1 σ ∧ StepCfgFP σ₀ σ :=
  run_refines_fp (fun _ _ h hf => h.stepCfgFP hf) n k hinv hpre

/-! ## Decode certificates for FP words -/

-- flw fa0, 0(a1)
example : ∃ i D, Cert32 toSailFPAll 0x0005a507#32 i D := ⟨_, _, by decode_cert⟩
-- fld fa0, 0(a1)
example : ∃ i D, Cert32 toSailFPAll 0x0005b507#32 i D := ⟨_, _, by decode_cert⟩
-- fsw fa0, 0(a1)
example : ∃ i D, Cert32 toSailFPAll 0x00a5a027#32 i D := ⟨_, _, by decode_cert⟩
-- fsd fa0, 0(a1)
example : ∃ i D, Cert32 toSailFPAll 0x00a5b027#32 i D := ⟨_, _, by decode_cert⟩
-- fadd.d fa0, fa0, fa1 (rm = dyn)
example : ∃ i D, Cert32 toSailFPAll 0x02b57553#32 i D := ⟨_, _, by decode_cert⟩

end RV64.User.SailRefine
