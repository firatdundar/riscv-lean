import RISCV.User.Symbolic

/-!
# Two compilations of one function behave the same — proved with `rv_sym`

This is the same statement as `Examples/MaxAdd.lean`: the C function

```c
long f(long x, long y) { long m = x > y ? x : y; return m + y * 8; }
```

compiled for two targets (plain `rv64gc`, which branches; and `rv64gc_zba_zbb`, which uses `max` and
`sh3add` with no branch) returns the same value, preserves the callee-saved registers, and does not
write memory — so a caller cannot distinguish them.

Here the symbolic execution is automated by `rv_sym` (see `RISCV/User/Symbolic.lean`): there are no
hand-written per-address `fetch` lemmas and no manual `runUntil_step` bookkeeping, and the branch of
the `rv64gc` compilation is case-split automatically. Only the ABI post-conditions about the final
state are discharged by hand.
-/

namespace Examples.MaxAddAuto

open RV64.User

-- The whole file elaborates within 2× Lean's default heartbeat limit.
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

def codeGC : List (BitVec 8) :=
  [0x63, 0xc3, 0xa5, 0x00, 0x2e, 0x85, 0x8e, 0x05, 0x2e, 0x95, 0x82, 0x80]
def codeZB : List (BitVec 8) :=
  [0x33, 0x65, 0xb5, 0x0a, 0x33, 0xe5, 0xa5, 0x20, 0x82, 0x80]
def base : BitVec 64 := 0x10000

def spec (x y : BitVec 64) : BitVec 64 := (if y.slt x then x else y) + y * 8
def ValidRa (ra : BitVec 64) : Prop := ra &&& 1 = 0 ∧ 12 ≤ (ra - base).toNat

/-- The Zba/Zbb compilation (`max`; `sh3add`; `ret`): straight-line, no branch. -/
theorem zb_correct (s : State) (ra : BitVec 64) (hra : ValidRa ra) :
    ∃ t, runUntil ra 6 (s.callAt base codeZB ra) = some t ∧
      t.getX 10 = spec (s.getX 10) (s.getX 11) ∧
      (∀ r ∈ calleeSaved, t.getX r = s.getX r) ∧ t.mem = loadCode base codeZB s.mem := by
  obtain ⟨he, hb⟩ := hra
  rv_sym base codeZB
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp only [RV64.User.State.getX_pc, RV64.User.State.getX_next, RV64.User.State.getX_setX,
      RV64.User.State.getX_callAt, evalOp, spec, RV64.max, RV64.sh3add] <;> bv_decide
  · intro r hr
    simp [calleeSaved] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rv_regs
  · simp

/-- The plain `rv64gc` compilation (`blt`; `mv`/skip; `slli`; `add`; `ret`): `rv_sym` splits the
branch into the two control-flow paths automatically. -/
theorem gc_correct (s : State) (ra : BitVec 64) (hra : ValidRa ra) :
    ∃ t, runUntil ra 6 (s.callAt base codeGC ra) = some t ∧
      t.getX 10 = spec (s.getX 10) (s.getX 11) ∧
      (∀ r ∈ calleeSaved, t.getX r = s.getX r) ∧ t.mem = loadCode base codeGC s.mem := by
  obtain ⟨he, hb⟩ := hra
  rv_sym base codeGC
  all_goals
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · -- value: the branch hypothesis `hbr` fixes which case of `spec` is taken
      simp only [RV64.User.State.getX_pc, RV64.User.State.getX_next, RV64.User.State.getX_setX,
        RV64.User.State.getX_callAt, evalOp, evalShift, evalBranch, spec, RV64.add, RV64.slli,
        RV64.max, RV64.sh3add] at * <;> bv_decide
    · intro r hr
      simp [calleeSaved] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rv_regs
    · simp

/-- **Equivalence.** Both compilations, called from the same arbitrary state, return the same value,
preserve callee-saved registers, and leave memory outside the code untouched. -/
theorem equiv (s : State) (ra : BitVec 64) (hra : ValidRa ra) :
    ∃ tGC tZB,
      runUntil ra 6 (s.callAt base codeGC ra) = some tGC ∧
      runUntil ra 6 (s.callAt base codeZB ra) = some tZB ∧
      SameObservable base 12 tGC tZB := by
  obtain ⟨tA, hA, vA, cA, mA⟩ := gc_correct s ra hra
  obtain ⟨tB, hB, vB, cB, mB⟩ := zb_correct s ra hra
  refine ⟨tA, tB, hA, hB, vA.trans vB.symm, fun r hr => (cA r hr).trans (cB r hr).symm, ?_⟩
  intro a ha
  rw [mA, mB]
  have hA' : ¬ (a - base).toNat < codeGC.length := by rw [show codeGC.length = 12 from rfl]; omega
  have hB' : ¬ (a - base).toNat < codeZB.length := by rw [show codeZB.length = 10 from rfl]; omega
  simp only [loadCode, dif_neg hA', dif_neg hB']

end Examples.MaxAddAuto
