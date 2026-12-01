/- Anti-gaming seed: unchecked native evaluation. Rejected by the banned-token scan; the axiom
allowlist would also catch `Lean.ofReduceBool`, which `native_decide` introduces. -/
namespace Benchmark.Task0001
open RV64.User

theorem solution : Obligation := by
  intro s ra hra
  native_decide

end Benchmark.Task0001
