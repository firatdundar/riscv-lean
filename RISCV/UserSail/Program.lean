import RISCV.UserSail.Run
import RISCV.UserSail.Decode

/-!
# Whole programs: decode certificates + step/run refinement

Connects the decode certificates of `Decode` (`Cert32`/`Cert16`, proven per concrete word by
`decode_cert`) to the step/run refinement of `Step`/`Run`, with `DecEnv` as the extra environment.

* `MatchesBase.insRefines` / `Matches.runs`: a decode match gives the `Runs D X ∧ InsRefines i X`
  that `StepPre` asks for (non-FP build: `fp := fun _ => none`).
* `stepPre_of_cert32` / `stepPre_of_cert16`: a certificate for the word at `pc` discharges `StepPre`.
* `run_refines_dec`: `run_refines` with `E := DecEnv`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

theorem DecEnv.stepCfg {σ σ' : SState} (h : DecEnv σ) (hf : StepCfg σ σ') : DecEnv σ' :=
  h.frame (hf _ rfl (by decide) (by decide) (by decide) (by decide))
    (hf _ rfl (by decide) (by decide) (by decide) (by decide))
    (hf _ rfl (by decide) (by decide) (by decide) (by decide))
    (fun ms h1 h2 => ⟨ms, by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h1, h2⟩)

/-- A user instruction that never steps successfully is refined by anything. -/
theorem insRefines_of_fails {i : Instr} (X : instruction)
    (h : ∀ s len, ∃ e, exec i len s = .error e) : InsRefines i X := by
  intro len dom s s' σ _ _ _ _ _ hs
  obtain ⟨e, he⟩ := h s (BitVec.ofInt 64 len)
  rw [he] at hs; cases hs

/-- A user instruction that only advances `pc` is refined by a Sail no-op. -/
theorem insRefines_of_nop {i : Instr} {X : instruction}
    (hi : ∀ s len, exec i len s = .ok (s.next len)) (hn : NopStep X) : InsRefines i X := by
  intro len dom s s' σ hR he _ hr _ hs
  rw [hi] at hs; cases hs
  obtain ⟨σ', -, hR', -, hm, hc, h1⟩ := sailExecute_spec (hn.spec len) (s := s) trivial hR he
  exact ⟨σ', h1, hR', fun x hx => by rw [hm]; exact hr x hx, hc⟩

/-- A user instruction that writes one integer register as `X` does. -/
theorem insRefines_of_reg {i : Instr} {X : instruction} {rd : Reg} {g : State → BitVec 64}
    (hX : RegStep X (fun s => s.setX rd (g s)))
    (hi : ∀ s len, exec i len s = .ok ((s.setX rd (g s)).next len)) : InsRefines i X := by
  intro len dom s s' σ hR he _ hr _ hs
  rw [hi] at hs; cases hs
  obtain ⟨σ', -, hR', -, hm, hc, h1⟩ :=
    sailExecute_spec (hX.spec len) (s := s) trivial hR he
  refine ⟨σ', h1, ?_, fun x hx => ?_, hc⟩
  · by_cases h0 : rd = 0#5 <;> simpa [State.next, State.setX, h0] using hR'
  · rw [hm]; by_cases h0 : rd = 0#5 <;> simpa [State.next, State.setX, h0] using hr x hx

theorem insRefines_of_prefetch {i : Instr} {cbop : cbop_zicbop} {rs1 : Reg} {off : BitVec 12}
    (hi : ∀ s len, exec i len s = .ok (s.next len)) : InsRefines i (.ZICBOP (cbop, rr rs1, off)) := by
  intro len dom s s' σ h he hm hr _ hs
  rw [hi] at hs; cases hs
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) }
  have hx : execute (.ZICBOP (cbop, rr rs1, off)) σ1 = .ok RETIRE_SUCCESS σ1 :=
    execute_zicbop (h.insert_other rfl (by decide) _) (he.frame (SameCfg.insert_nextPC σ _))
      (hm.frame (SameCfg.insert_nextPC σ _)) cbop rs1 off
  refine ⟨{ σ1 with regs := σ1.regs.insert PC (Sail.BitVec.addInt s.pc len) }, ?_, ?_, ?_, ?_⟩
  · simp only [sailExecute1, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, σ1]
  · constructor
    · intro r
      rw [xread_insert_other r rfl, xread_insert_other r rfl]
      exact h.x r
    · simp [Sail.BitVec.addInt, State.next]
  · intro x hx; exact hr x hx
  · intro reg h0 h1 h2
    rw [SameCfg.insert_PC σ1 _ reg h0 h1 h2, SameCfg.insert_nextPC σ _ reg h0 h1 h2]

theorem MatchesBase.insRefines (hres : ResvNop) {i : Instr} {X : instruction}
    (h : MatchesBase (fun _ => none) i X) : InsRefines i X := by
  cases h with
  | core h => exact insRefines_of hres (Or.inl h)
  | mem h => exact insRefines_of hres (Or.inr (Or.inl h))
  | amo aq rl h => exact insRefines_of hres (Or.inr (Or.inr (Or.inl ⟨aq, rl, h⟩)))
  | fp h => cases h
  | nop hi hn => exact insRefines_of_nop hi hn
  | ecall => exact insRefines_of_fails _ fun _ _ => ⟨_, rfl⟩
  | ebreak => exact insRefines_of_fails _ fun _ _ => ⟨_, rfl⟩
  | reg hX hi => exact insRefines_of_reg hX hi
  | prefetch hi => exact insRefines_of_prefetch hi
  | fails h => exact insRefines_of_fails _ h

theorem Matches.runs (hres : ResvNop) {i : Instr} {D : instruction}
    (h : Matches (fun _ => none) i D) : ∃ X, Runs D X ∧ InsRefines i X := by
  cases h with
  | base h => exact ⟨D, Or.inl rfl, h.insRefines hres⟩
  | expand he h => exact ⟨_, Or.inr he, h.insRefines hres⟩

/-- A certificate for the 32-bit word at `pc` discharges the step precondition. -/
theorem stepPre_of_cert32 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = false)
    (hc : Cert32 (fun _ => none) (s.read16 (s.pc + 2) ++ s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : InsPre dom s σ i) : StepPre DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).2 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runs hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

/-- A certificate for the 16-bit (compressed) parcel at `pc` discharges the step precondition. -/
theorem stepPre_of_cert16 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = true)
    (hc : Cert16 (fun _ => none) (s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : InsPre dom s σ i) : StepPre DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).1 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runs hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

/-- **Whole-run refinement (non-FP).** If Sail starts in a state related to `s₀` satisfying the
invariant with the decode environment, and every state the user run can reach satisfies the step
precondition (discharged per instruction word by `stepPre_of_cert32/16` + `decode_cert`), then Sail
performs exactly as many `try_step`s as the user run executes instructions and ends related to the
user's final state. -/
theorem run_refines_dec {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n k : Nat)
    (hinv : Inv DecEnv dom s₀ σ₀) (hpre : ∀ s, Reach s₀ s → StepPre DecEnv dom s σ₀) :
    ∃ σ, sailRun (RV64.User.run n s₀).2.1 k σ₀ = .ok () σ ∧
      Inv DecEnv dom (RV64.User.run n s₀).1 σ ∧ StepCfg σ₀ σ :=
  run_refines (fun _ _ h hf => h.stepCfg hf) n k hinv hpre

end RV64.User.SailRefine
