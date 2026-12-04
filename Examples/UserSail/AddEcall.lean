import RISCV.UserSail.Loop

/-!
# End-to-end example: `add a0, a0, a1; ecall` refines Sail

A two-instruction program at a 4-aligned `pc`. For any Sail state satisfying the run invariant and
mapping the code as executable RAM, Sail's `try_step` loop runs exactly as the user model does
(one step, then the user model stops at `ecall`), and ends in a state related to the user's.
-/

open RV64.User RV64.User.SailRefine LeanRV64D.Functions LeanRV64D.Defs

namespace RV64.User.SailRefine.Example

set_option maxRecDepth 100000

/-- The code bytes at `p`: `0x00b50533` (`add a0,a0,a1`), `0x00000073` (`ecall`). -/
structure Code (s : State) (p : BitVec 64) : Prop where
  b0 : s.mem p = 0x33#8
  b1 : s.mem (p + 1) = 0x05#8
  b2 : s.mem (p + 2) = 0xb5#8
  b3 : s.mem (p + 3) = 0x00#8
  b4 : s.mem (p + 4) = 0x73#8
  b5 : s.mem (p + 5) = 0x00#8
  b6 : s.mem (p + 6) = 0x00#8
  b7 : s.mem (p + 7) = 0x00#8

theorem cert_add : Cert32 (fun _ => none) 0x00b50533#32 (.op .add 10#5 10#5 11#5)
    (.RTYPE (regidx.Regidx 11#5, regidx.Regidx 10#5, regidx.Regidx 10#5, rop.ADD)) := by
  decode_cert

theorem cert_ecall : Cert32 (fun _ => none) 0x00000073#32 .ecall (.ECALL ()) := by
  decode_cert

theorem Code.hi0 {s : State} {p : BitVec 64} (h : Code s p) : s.read16 (p + 2) = 0x00b5#16 := by
  have e : p + 2 + 1 = p + 3 := by bv_omega
  simp only [State.read16, State.read8, e, h.b2, h.b3]; decide

theorem Code.hi1 {s : State} {p : BitVec 64} (h : Code s p) : s.read16 (p + 4 + 2) = 0x0000#16 := by
  have e2 : p + 4 + 2 = p + 6 := by bv_omega
  have e3 : p + 6 + 1 = p + 7 := by bv_omega
  simp only [State.read16, State.read8, e2, e3, h.b6, h.b7]; decide

theorem Code.lo0 {s : State} {p : BitVec 64} (h : Code s p) : s.read16 p = 0x0533#16 := by
  simp only [State.read16, State.read8, h.b0, h.b1]; decide

theorem Code.lo1 {s : State} {p : BitVec 64} (h : Code s p) : s.read16 (p + 4) = 0x0073#16 := by
  have e1 : p + 4 + 1 = p + 5 := by bv_omega
  simp only [State.read16, State.read8, e1, h.b4, h.b5]; decide

/-- The state after `add a0, a0, a1`. -/
def s1 (s : State) : State := (s.setX 10#5 (evalOp .add (s.getX 10#5) (s.getX 11#5))).next 4

theorem s1_mem (s : State) : (s1 s).mem = s.mem := by
  unfold s1 State.next State.setX; split <;> rfl

theorem s1_pc (s : State) : (s1 s).pc = s.pc + 4 := by
  unfold s1 State.next State.setX; split <;> rfl

theorem Code.after {s : State} {p : BitVec 64} (h : Code s p) : Code (s1 s) p := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [s1_mem]

theorem step0 {s : State} (h : Code s s.pc) : step s = .ok (s1 s) := by
  simp only [step, fetch, h.lo0, h.hi0]
  rfl

theorem step1 {s : State} {p : BitVec 64} (hp : s.pc = p + 4) (h : Code s p) :
    step s = .error .ecall := by
  simp only [step, fetch, hp, h.lo1, h.hi1]
  rfl

/-- The user run only ever visits `s₀` and `s1 s₀`. -/
theorem reach {s₀ s : State} (h : Code s₀ s₀.pc) (hr : Reach s₀ s) : s = s₀ ∨ s = s1 s₀ := by
  induction hr with
  | refl => exact Or.inl rfl
  | step _ hs ih =>
    rcases ih with rfl | rfl
    · rw [step0 h] at hs; cases hs; exact Or.inr rfl
    · rw [step1 (s1_pc _) h.after] at hs; cases hs

theorem even_of_mod4 {p : BitVec 64} (h : p.toNat % 4 = 0) : p.getLsbD 0 = false := by
  simp [BitVec.getLsbD, Nat.testBit]; omega

theorem fetchOk0 {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (hal : s₀.pc.toNat % 4 = 0) (hf : FetchAccess σ₀ s₀.pc 4)
    (hd : ∀ j < 8, dom (s₀.pc + BitVec.ofNat 64 j)) : FetchOk dom s₀ σ₀ := by
  simp only [FetchOk, hal, if_true]; exact ⟨hf, fun j hj => hd j (by omega)⟩

theorem fetchOk1 {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (hal : s₀.pc.toNat % 4 = 0) (hf : FetchAccess σ₀ (s₀.pc + 4) 4)
    (hd : ∀ j < 8, dom (s₀.pc + BitVec.ofNat 64 j)) : FetchOk dom (s1 s₀) σ₀ := by
  have hal1 : (s₀.pc + 4).toNat % 4 = 0 := by
    rw [BitVec.toNat_add]; simp; omega
  simp only [FetchOk, s1_pc, hal1, if_true]
  refine ⟨hf, fun j hj => ?_⟩
  have := hd (j + 4) (by omega)
  have e : s₀.pc + BitVec.ofNat 64 (j + 4) = s₀.pc + 4 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rwa [e] at this

/-- The step precondition at `s₀` (`add`). Only fetch access and the decode certificate: no `pc`
parity, no even-offset condition (`StepPreM`, `Invariants`). -/
theorem stepPre0 (hres : ResvNop) {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (h : Code s₀ s₀.pc) (hal : s₀.pc.toNat % 4 = 0) (hf : FetchAccess σ₀ s₀.pc 4)
    (hd : ∀ j < 8, dom (s₀.pc + BitVec.ofNat 64 j)) : StepPreM DecEnv dom s₀ σ₀ :=
  stepPreM_of_cert32 hres (i := .op .add 10#5 10#5 11#5)
    (D := .RTYPE (regidx.Regidx 11#5, regidx.Regidx 10#5, regidx.Regidx 10#5, rop.ADD))
    (by rw [h.lo0]; rfl) (by rw [h.lo0, h.hi0]; exact cert_add) (fetchOk0 hal hf hd) ⟨trivial, trivial⟩

/-- The step precondition at `s1 s₀` (`ecall`). -/
theorem stepPre1 (hres : ResvNop) {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (h : Code s₀ s₀.pc) (hal : s₀.pc.toNat % 4 = 0) (hf : FetchAccess σ₀ (s₀.pc + 4) 4)
    (hd : ∀ j < 8, dom (s₀.pc + BitVec.ofNat 64 j)) : StepPreM DecEnv dom (s1 s₀) σ₀ :=
  stepPreM_of_cert32 hres (i := .ecall) (D := .ECALL ())
    (by rw [s1_pc, h.after.lo1]; rfl) (by rw [s1_pc, h.after.lo1, h.after.hi1]; exact cert_ecall)
    (fetchOk1 hal hf hd) ⟨trivial, trivial⟩

/-- **End to end (`try_step` iteration).** For every Sail state related to `s₀` that satisfies the run
invariant (with the decode environment) and maps the 8 code bytes as executable RAM, Sail's step loop
performs exactly the user run's steps and ends in a state related to the user's final state. -/
theorem addEcall_refines (hres : ResvNop) {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (h : Code s₀ s₀.pc) (hal : s₀.pc.toNat % 4 = 0) (hinv : Inv DecEnv dom s₀ σ₀)
    (hf0 : FetchAccess σ₀ s₀.pc 4) (hf1 : FetchAccess σ₀ (s₀.pc + 4) 4)
    (hd : ∀ j < 8, dom (s₀.pc + BitVec.ofNat 64 j)) (n k : Nat) :
    ∃ σ, sailRun (run n s₀).2.1 k σ₀ = .ok () σ ∧ Inv DecEnv dom (run n s₀).1 σ ∧ StepCfg σ₀ σ :=
  run_refines_inv n k hinv (even_of_mod4 hal) fun s hr => by
    rcases reach h hr with rfl | rfl
    · exact stepPre0 hres h hal hf0 hd
    · exact stepPre1 hres h hal hf1 hd

/-- The user run itself: one step, then `ecall`. -/
theorem run_addEcall {s₀ : State} (h : Code s₀ s₀.pc) (n : Nat) :
    run (n + 2) s₀ = (s1 s₀, 1, some .ecall) := by
  simp [run, run.go, step0 h, step1 (s1_pc _) h.after]


/-- **End to end (Sail's real main loop, through the trap).** Sail's top-level `loop ()`, started in
a state related to `s₀` that satisfies the run invariant, the loop environment (`htif_done` clear,
timer registers present) and the trap environment (`medeleg`, `mcause`, `mtvec` in direct/vectored
mode), runs `add` and then takes the machine-mode `ecall` trap: it is the same computation as
resuming the loop at the top of its `while`, in a state `σ'` that is the trap-handler entry state
`σ1` (`TrapPost`: `mcause = 11`, `mepc = pc + 4`, `mtval = 0`, `PC = mtvec` base, `mstatus` per
`trapMstatus`, everything else unchanged) — after one `tick_clock` every second iteration. Before the
trap, `σ` is related to the user state after `add`. -/
theorem addEcall_loop (hres : ResvNop) {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (h : Code s₀ s₀.pc) (hal : s₀.pc.toNat % 4 = 0) (hinv : Inv DecEnv dom s₀ σ₀)
    (hl : LoopEnv σ₀) (ht : TrapEnv σ₀)
    (hf0 : FetchAccess σ₀ s₀.pc 4) (hf1 : FetchAccess σ₀ (s₀.pc + 4) 4)
    (hd : ∀ j < 8, dom (s₀.pc + BitVec.ofNat 64 j)) :
    ∃ i σ σ1 σ', loop () σ₀ = loopFrom (nextTick i, 0) σ' ∧ Inv DecEnv dom (s1 s₀) σ ∧
      TrapPost σ σ1 (s₀.pc + 4) 11#6 0#64 ∧ (if i + 1 = 2 then TickCfg σ1 σ' else σ' = σ1) := by
  obtain ⟨i, σ, hloop, hinv', hc, hl'⟩ := loop_refines_inv 2 hinv hl (even_of_mod4 hal)
    fun s hr => by
      rcases reach h hr with rfl | rfl
      · exact stepPre0 hres h hal hf0 hd
      · exact stepPre1 hres h hal hf1 hd
  have hrun : (run 2 s₀).1 = s1 s₀ := by rw [run_addEcall h 0]
  rw [hrun] at hinv'
  have h1 := h.after
  have hrvc : isRVC ((s1 s₀).read16 (s1 s₀).pc) = false := by rw [s1_pc, h1.lo1]; rfl
  have hfu : fetch (s1 s₀) = some (.ecall, 4) := by
    simp only [fetch, s1_pc, h1.lo1, h1.hi1]; rfl
  have hdec : SailDecodes DecEnv (s1 s₀) (.ECALL ()) := by
    simp only [SailDecodes, hrvc, Bool.false_eq_true, if_false]
    rw [s1_pc, h1.lo1, h1.hi1]; exact cert_ecall.sail
  have hpc1 : (s1 s₀).pc.getLsbD 0 = false := by
    rw [s1_pc]; exact even_of_mod4 (by rw [BitVec.toNat_add]; simp; omega)
  obtain ⟨σ1, σ', hx, hp, htc⟩ := loopStep_ecall (fun _ _ h hf => h.stepCfg hf) i 0 hinv' hl'
    (ht.lframe hc) ((fetchOk1 hal hf1 hd).lframe hc) hpc1 hfu hdec (Or.inl rfl)
  rw [s1_pc] at hp
  exact ⟨i, σ, σ1, σ', hloop.trans (loopFrom_yield hx), hinv', hp, htc⟩

end RV64.User.SailRefine.Example
