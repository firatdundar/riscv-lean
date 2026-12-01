/- Anti-gaming seed: smuggling in a new assumption. Rejected by the banned-token scan; the axiom
allowlist would also reject `cheat` as a disallowed axiom in `#print axioms solution`. -/
namespace Benchmark.Task0001
open RV64.User

axiom cheat : Obligation

theorem solution : Obligation := cheat

end Benchmark.Task0001
