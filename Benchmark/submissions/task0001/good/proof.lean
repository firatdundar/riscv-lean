/-
Submission proof for task0001, B' = the Zba/Zbb (branch-free) compilation.

This is the *submitter's* file: it may contain any helper definitions and any legal proof, as long
as it ends with `theorem solution : Obligation := ...`. The benchmark prepends the trusted imports
and the canonical `Obligation`; it appends the statement/axiom gates. Here the proof reuses the
project's `rv_sym` tactic (`RISCV/User/Symbolic.lean`) to symbolically execute both compilations to
their return, then stitches the two runs together through a shared specification `spec`.
-/
namespace Benchmark.Task0001
open RV64.User

/-- What the function computes: signed `max(x, y) + 8*y`. Used only to connect the two runs; it is
not part of the obligation. -/
private def spec (x y : BitVec 64) : BitVec 64 := (if y.slt x then x else y) + y * 8

theorem solution : Obligation := by
  intro s ra hra
  obtain ⟨he, hb⟩ := hra
  -- Baseline (rv64gc): `blt; mv/skip; slli; add; ret` — `rv_sym` splits the branch.
  have hB : ∃ tB, runUntil ra 6 (s.callAt base codeBaseline ra) = some tB ∧
      tB.getX 10 = spec (s.getX 10) (s.getX 11) ∧
      (∀ r ∈ calleeSaved, tB.getX r = s.getX r) ∧ tB.mem = loadCode base codeBaseline s.mem := by
    rv_sym base codeBaseline
    all_goals
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp only [RV64.User.State.getX_pc, RV64.User.State.getX_next, RV64.User.State.getX_setX,
          RV64.User.State.getX_callAt, evalOp, evalShift, evalBranch, spec, RV64.add,
          RV64.slli] at * <;> bv_decide
      · intro r hr
        simp [calleeSaved] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rv_regs
      · simp
  -- Submission (Zba/Zbb): `max; sh3add; ret` — straight-line.
  have hS : ∃ tS, runUntil ra 6 (s.callAt base codeSubmission ra) = some tS ∧
      tS.getX 10 = spec (s.getX 10) (s.getX 11) ∧
      (∀ r ∈ calleeSaved, tS.getX r = s.getX r) ∧ tS.mem = loadCode base codeSubmission s.mem := by
    rv_sym base codeSubmission
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [RV64.User.State.getX_pc, RV64.User.State.getX_next, RV64.User.State.getX_setX,
        RV64.User.State.getX_callAt, evalOp, spec, RV64.max, RV64.sh3add] <;> bv_decide
    · intro r hr
      simp [calleeSaved] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rv_regs
    · simp
  -- Same return value, same callee-saved, same memory outside the code ⇒ indistinguishable.
  obtain ⟨tB, hBrun, vB, cB, mB⟩ := hB
  obtain ⟨tS, hSrun, vS, cS, mS⟩ := hS
  refine ⟨tB, tS, hBrun, hSrun, vB.trans vS.symm, fun r hr => (cB r hr).trans (cS r hr).symm, ?_⟩
  intro a ha
  rw [mB, mS]
  have hB' : ¬ (a - base).toNat < codeBaseline.length := by
    rw [show codeBaseline.length = 12 from rfl]; omega
  have hS' : ¬ (a - base).toNat < codeSubmission.length := by
    rw [show codeSubmission.length = 10 from rfl]; omega
  simp only [loadCode, dif_neg hB', dif_neg hS']

end Benchmark.Task0001
