/- Anti-gaming seed: a proof of a weaker statement (return value only — it drops the callee-saved
and memory clauses). The checker injects the canonical `Obligation` and the `example : Obligation :=
solution` gate, so this weaker `solution` fails to typecheck against the real statement and is
rejected at the kernel gate. -/
namespace Benchmark.Task0001
open RV64.User

private def spec (x y : BitVec 64) : BitVec 64 := (if y.slt x then x else y) + y * 8

theorem solution : Obligation := by
  intro s ra hra
  obtain ⟨he, hb⟩ := hra
  have hB : ∃ tB, runUntil ra 6 (s.callAt base codeBaseline ra) = some tB ∧
      tB.getX 10 = spec (s.getX 10) (s.getX 11) := by
    rv_sym base codeBaseline
    all_goals
      refine ⟨_, rfl, ?_⟩
      simp only [RV64.User.State.getX_pc, RV64.User.State.getX_next, RV64.User.State.getX_setX,
        RV64.User.State.getX_callAt, evalOp, evalShift, evalBranch, spec, RV64.add,
        RV64.slli] at * <;> bv_decide
  have hS : ∃ tS, runUntil ra 6 (s.callAt base codeSubmission ra) = some tS ∧
      tS.getX 10 = spec (s.getX 10) (s.getX 11) := by
    rv_sym base codeSubmission
    refine ⟨_, rfl, ?_⟩
    simp only [RV64.User.State.getX_pc, RV64.User.State.getX_next, RV64.User.State.getX_setX,
      RV64.User.State.getX_callAt, evalOp, spec, RV64.max, RV64.sh3add] <;> bv_decide
  obtain ⟨tB, hBrun, vB⟩ := hB
  obtain ⟨tS, hSrun, vS⟩ := hS
  exact ⟨tB, tS, hBrun, hSrun, vB.trans vS.symm⟩

end Benchmark.Task0001
