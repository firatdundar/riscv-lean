import RISCV.UserSail.Loop
import RISCV.UserSail.ProgramFP
import RISCV.UserSail.TrapFP

/-!
# Sail's top-level main loop, with floating point

The FP counterpart of `Loop`: one iteration of Sail's `loop` (`try_step`, bookkeeping, every second
iteration `tick_clock`) refines one user step under the FP invariant `InvFP` (`loopStep_refines_fp`),
whole runs (`loopWhile_refines_fp`, `loop_refines_fp_dec`, `loop_refines_fp_inv`), and the
`ecall`/`ebreak` traps inside the loop keep the FP relation (`loopStep_ecall_fp`,
`loopStep_ebreak_fp`). The frame `LoopCfgFP` is `StepCfgFP` plus the timer registers
`mcycle`/`mtime`/`mip`. Also `StepPreMFP`/`run_refines_fp_inv`: the FP step precondition without
the parts the invariants provide (even `pc` after the start, even offsets).

Like `FP`, this file needs Sail patched with `deaxiomatize_sail.py --shared --fix-flen`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1
open Sail LeanRV64D

namespace RV64.User.SailRefine

set_option linter.unusedSimpArgs false

/-! ## The FP loop frame -/

/-- `σ'` agrees with `σ` on every register except `x1..x31`, `f0..f31`, `PC`, `nextPC`, `minstret`,
`minstret_increment`, `fcsr`, `mstatus` (written by `try_step`) and `mcycle`, `mtime`, `mip` (written by
`tick_clock`), and `mstatus` is at most marked FP-dirty. -/
def LoopCfgFP (σ σ' : SState) : Prop :=
  (∀ reg, xnum reg = 0 → fnum reg = 0 → reg ≠ PC → reg ≠ nextPC → reg ≠ minstret →
    reg ≠ minstret_increment → reg ≠ fcsr → reg ≠ mstatus → reg ≠ mcycle → reg ≠ mtime → reg ≠ mip →
    σ'.regs.get? reg = σ.regs.get? reg) ∧ MstStep σ σ'

theorem LoopCfgFP.refl (σ : SState) : LoopCfgFP σ σ :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, MstStep.refl σ⟩

theorem LoopCfgFP.trans {σ σ1 σ2 : SState} (h1 : LoopCfgFP σ σ1) (h2 : LoopCfgFP σ1 σ2) :
    LoopCfgFP σ σ2 :=
  ⟨fun reg a b c d e f g k l m n => (h2.1 reg a b c d e f g k l m n).trans (h1.1 reg a b c d e f g k l m n),
    h1.2.trans h2.2⟩

theorem StepCfgFP.loop {σ σ' : SState} (h : StepCfgFP σ σ') : LoopCfgFP σ σ' :=
  ⟨fun reg a b c d e f g k _ _ _ => h.1 reg a b c d e f g k, h.2⟩

theorem TickCfg.loopFP {σ σ' : SState} (h : TickCfg σ σ') : LoopCfgFP σ σ' :=
  ⟨fun reg _ _ _ _ _ _ _ _ l m n => h.frame reg l m n,
    (MstStep.refl σ).of_eq (h.frame _ (by decide) (by decide) (by decide))⟩

/-- Apply `LoopCfgFP` to a configuration register (all side conditions by `decide`). -/
macro "lfpcfg " h:term : term =>
  `(($h).1 _ rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))

theorem Env.lfpframe {σ σ' : SState} (h : Env σ) (hf : LoopCfgFP σ σ') : Env σ' where
  priv := by rw [lfpcfg hf]; exact h.priv
  misa := by rw [lfpcfg hf]; exact h.misa
  seccfg := by rw [lfpcfg hf]; exact h.seccfg

theorem MemEnv.lfpframe {σ σ' : SState} (h : MemEnv σ) (hf : LoopCfgFP σ σ') : MemEnv σ' where
  mstatus := MstStep.mprv0 h.mstatus hf.2
  pmm := by rw [lfpcfg hf]; exact h.pmm
  pmpcfg := by rw [lfpcfg hf]; exact h.pmpcfg
  pmpaddr := by rw [lfpcfg hf]; exact h.pmpaddr
  pma := by rw [lfpcfg hf]; exact h.pma

theorem FPEnv.lfpframe {σ σ' : SState} (h : FPEnv σ) (hf : LoopCfgFP σ σ') : FPEnv σ' where
  mstatus := by
    obtain ⟨m, hm, hfs⟩ := h.mstatus
    rcases hf.2 m hm with h' | h'
    · exact ⟨m, h', hfs⟩
    · exact ⟨mstDirty m, h', mstDirty_FS m⟩
  misa := by rw [lfpcfg hf]; exact h.misa

theorem StepEnv.lfpframe {σ σ' : SState} (h : StepEnv σ) (hf : LoopCfgFP σ σ')
    (hmi : ∃ v, σ'.regs.get? minstret = some v) (hmip : ∃ v, σ'.regs.get? mip = some v) :
    StepEnv σ' where
  h_active := by rw [lfpcfg hf]; exact h.h_active
  h_mie := by rw [lfpcfg hf]; exact h.h_mie
  h_mip := hmip
  h_mideleg := by rw [lfpcfg hf]; exact h.h_mideleg
  h_meip := by rw [lfpcfg hf]; exact h.h_meip
  h_seip := by rw [lfpcfg hf]; exact h.h_seip
  h_elp := by rw [lfpcfg hf]; exact h.h_elp
  h_mcountinhibit := by rw [lfpcfg hf]; exact h.h_mcountinhibit
  h_minstretcfg := by rw [lfpcfg hf]; exact h.h_minstretcfg
  h_minstret := hmi

theorem Access.lfpframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : Access σ a w perm) (hf : LoopCfgFP σ σ') : Access σ' a w perm where
  width := h.width
  nowrap := h.nowrap
  pma := by unfold PmaOk; rw [lfpcfg hf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [lfpcfg hf]; exact hb1, hb2⟩

theorem AtomRegion.lfpframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : AtomRegion σ a w perm) (hf : LoopCfgFP σ σ') : AtomRegion σ' a w perm where
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [lfpcfg hf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [lfpcfg hf]; exact hb1, hb2⟩

theorem FetchAccess.lfpframe {σ σ' : SState} {a : BitVec 64} {w : Nat}
    (h : FetchAccess σ a w) (hf : LoopCfgFP σ σ') : FetchAccess σ' a w where
  width := h.width
  aligned := h.aligned
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [lfpcfg hf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [lfpcfg hf]; exact hb1, hb2⟩

theorem InsPreFP.lfpframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState} {i : Instr}
    (h : InsPreFP dom s σ i) (hf : LoopCfgFP σ σ') : InsPreFP dom s σ' i := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨h1, h2, ?_, ?_⟩, ?_⟩
  · cases i <;> simp only [MemOk] at h3 ⊢
    case load => exact ⟨h3.1.lfpframe hf, h3.2⟩
    case store => exact h3.lfpframe hf
  · cases i <;> simp only [AmoOk] at h4 ⊢
    case amo => exact ⟨h4.1.lfpframe hf, h4.2⟩
    case lr => exact ⟨h4.1.lfpframe hf, h4.2⟩
    case sc => exact ⟨h4.1.lfpframe hf, h4.2⟩
  · cases i <;> simp only [FPMemOk] at h5 ⊢
    case fload => exact ⟨h5.1.lfpframe hf, h5.2⟩
    case fstore => exact h5.lfpframe hf

theorem FetchOk.lfpframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : FetchOk dom s σ) (hf : LoopCfgFP σ σ') : FetchOk dom s σ' := by
  unfold FetchOk at h ⊢
  by_cases hc : s.pc.toNat % 4 = 0
  · simp only [hc, if_true] at h ⊢; exact ⟨h.1.lfpframe hf, h.2⟩
  · simp only [hc, if_false] at h ⊢
    exact ⟨h.1.lfpframe hf, h.2.1, fun hr => ⟨(h.2.2 hr).1.lfpframe hf, (h.2.2 hr).2⟩⟩

theorem StepPreFP.lfpframe {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : StepPreFP E dom s σ) (hf : LoopCfgFP σ σ') : StepPreFP E dom s σ' where
  fetch := h.fetch.lfpframe hf
  ins i len hi := ⟨(h.ins i len hi).1.lfpframe hf, (h.ins i len hi).2⟩

theorem DecEnv.lfpframe {σ σ' : SState} (h : DecEnv σ) (hf : LoopCfgFP σ σ') : DecEnv σ' :=
  h.frame (lfpcfg hf) (lfpcfg hf) (lfpcfg hf) (fun ms h1 h2 => by
    rcases hf.2 ms h1 with h' | h'
    · exact ⟨ms, h', h2⟩
    · exact ⟨mstDirty ms, h', mstDirty_FS ms⟩)

theorem LoopEnv.fpframe {σ σ' : SState} (h : LoopEnv σ) (hf : StepCfgFP σ σ') : LoopEnv σ' where
  done := by rw [fpcfg hf]; exact h.done
  mcyclecfg := by rw [fpcfg hf]; exact h.mcyclecfg
  mcycle := by rw [fpcfg hf]; exact h.mcycle
  mtime := by rw [fpcfg hf]; exact h.mtime
  mtimecmp := by rw [fpcfg hf]; exact h.mtimecmp
  menvcfg := by rw [fpcfg hf]; exact h.menvcfg
  stimecmp := by rw [fpcfg hf]; exact h.stimecmp

theorem TrapEnv.lfpframe {σ σ' : SState} (h : TrapEnv σ) (hf : LoopCfgFP σ σ') : TrapEnv σ' where
  medeleg := by rw [lfpcfg hf]; exact h.medeleg
  mcause := by rw [lfpcfg hf]; exact h.mcause
  mtvec := by rw [lfpcfg hf]; exact h.mtvec

/-- `RF` survives `tick_clock`. -/
theorem RF.tframe {s : State} {σ σ' : SState} (h : RF s σ) (hf : TickCfg σ σ') : RF s σ' :=
  h.regs_frame fun reg hr => hf.frame reg (fnum_ne_zero_ne hr rfl (by decide))
    (fnum_ne_zero_ne hr rfl (by decide)) (fnum_ne_zero_ne hr rfl (by decide))

/-- The FP invariant survives `tick_clock`. -/
theorem InvFP.tframe {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState} (h : InvFP E dom s σ) (hf : TickCfg σ σ') :
    InvFP E dom s σ' where
  rel := h.rel.tframe hf
  rf := h.rf.tframe hf
  env := h.env.lfpframe hf.loopFP
  fenv := h.fenv.lfpframe hf.loopFP
  mem := h.mem.lfpframe hf.loopFP
  step := h.step.lfpframe hf.loopFP
    (by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.step.h_minstret) hf.mip
  rmem := by unfold RMem; rw [hf.mem]; exact h.rmem
  extra := hE _ _ h.extra hf.loopFP

/-! ## One iteration of the main loop -/

/-- **Loop-iteration refinement with FP.** One iteration of Sail's main loop refines one user step
(FP instructions included): from `InvFP`, the loop environment and the FP step precondition, it
yields `(nextTick i, k)` in a state satisfying `InvFP` for the user's next state and `LoopEnv`. -/
theorem loopStep_refines_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s s' : State} {σ : SState} (i k : Nat)
    (hinv : InvFP E dom s σ) (hl : LoopEnv σ) (hpre : StepPreFP E dom s σ)
    (hstep : RV64.User.step s = .ok s') :
    ∃ σ', loopStep () (i, k) σ = .ok (.yield (nextTick i, k)) σ' ∧ InvFP E dom s' σ' ∧
      LoopCfgFP σ σ' ∧ LoopEnv σ' := by
  obtain ⟨σ1, h1, hinv1, hc1⟩ :=
    step_refines_fp (fun σ σ' h hf => hE σ σ' h hf.loop) k hinv hpre hstep
  have hl1 := hl.fpframe hc1
  obtain ⟨σ', hx, ht⟩ :=
    loopStep_of_try_step i k hinv.env hinv.step hl.done h1 hinv1.env hinv1.step hl1
  refine ⟨σ', hx, ?_⟩
  by_cases hi2 : i + 1 = 2
  · simp only [hi2, if_true] at ht
    exact ⟨hinv1.tframe hE ht, hc1.loop.trans ht.loopFP, hl1.tframe ht⟩
  · simp only [hi2, if_false] at ht
    subst ht
    exact ⟨hinv1, hc1.loop, hl1⟩

/-! ## The main loop over a whole run -/

theorem loopWhile_go_refines_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (hpre : ∀ s, Reach s₀ s → StepPreFP E dom s σ₀) :
    ∀ (n j i k : Nat) (s : State) (σ : SState), Reach s₀ s → InvFP E dom s σ → LoopEnv σ →
      LoopCfgFP σ₀ σ → ∃ i' σ', loopWhile (i, k) σ = loopWhile (i', k) σ' ∧
        InvFP E dom (RV64.User.run.go n j s).1 σ' ∧ LoopCfgFP σ₀ σ' ∧ LoopEnv σ' := by
  intro n
  induction n with
  | zero =>
    intro j i k s σ _ hinv hl hc
    exact ⟨i, σ, rfl, hinv, hc, hl⟩
  | succ n ih =>
    intro j i k s σ hreach hinv hl hc
    simp only [RV64.User.run.go]
    cases hst : RV64.User.step s with
    | error e => exact ⟨i, σ, rfl, hinv, hc, hl⟩
    | ok s' =>
      simp only
      obtain ⟨σ1, h1, hinv1, hc1, hl1⟩ :=
        loopStep_refines_fp hE i k hinv hl ((hpre s hreach).lfpframe hc) hst
      obtain ⟨i', σ2, h2, hinv2, hc2, hl2⟩ :=
        ih (j + 1) (nextTick i) k s' σ1 (hreach.step hst) hinv1 hl1 (hc.trans hc1)
      exact ⟨i', σ2, (loopWhile_yield h1).trans h2, hinv2, hc2, hl2⟩

/-- **Main-loop refinement with FP.** Sail's main-loop `while`, started in a state satisfying `InvFP`
and the loop environment, executes the user run `run n s₀` (FP instructions included) step for step,
and is then again at the top of the loop in a state related to the user's final state (integer and
FP registers, `fcsr`, memory on `dom`), with `htif_done` still clear. -/
theorem loopWhile_refines_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n i k : Nat)
    (hinv : InvFP E dom s₀ σ₀) (hl : LoopEnv σ₀) (hpre : ∀ s, Reach s₀ s → StepPreFP E dom s σ₀) :
    ∃ i' σ, loopWhile (i, k) σ₀ = loopWhile (i', k) σ ∧
      InvFP E dom (RV64.User.run n s₀).1 σ ∧ LoopCfgFP σ₀ σ ∧ LoopEnv σ :=
  loopWhile_go_refines_fp hE hpre n 0 i k s₀ σ₀ Reach.refl hinv hl (LoopCfgFP.refl _)

/-- **Sail's `loop` refines a user run, with FP.** Running Sail's top-level `loop ()` from `σ₀` is
the same as resuming it, at the top of its `while`, from a state related to `(run n s₀).1`. -/
theorem loop_refines_fp_dec {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n : Nat)
    (hinv : InvFP DecEnv dom s₀ σ₀) (hl : LoopEnv σ₀)
    (hpre : ∀ s, Reach s₀ s → StepPreFP DecEnv dom s σ₀) :
    ∃ i' σ, loop () σ₀ = loopFrom (i', 0) σ ∧
      InvFP DecEnv dom (RV64.User.run n s₀).1 σ ∧ LoopCfgFP σ₀ σ ∧ LoopEnv σ := by
  obtain ⟨i', σ, h, hinv', hc, hl'⟩ :=
    loopWhile_refines_fp (fun _ _ h hf => h.lfpframe hf) n 0 0 hinv hl hpre
  exact ⟨i', σ, by rw [loop_eq_loopFrom]; exact loopFrom_congr h, hinv', hc, hl'⟩

/-! ## The step precondition without the invariant parts -/

/-- `StepPreFP` minus what the invariants provide (even `pc`, even offsets). -/
structure StepPreMFP (E : SState → Prop) (dom : BitVec 64 → Prop) (s : State) (σ : SState) :
    Prop where
  fetch : FetchOk dom s σ
  ins : ∀ i len, RV64.User.fetch s = some (i, len) →
    (MemOk dom s σ i ∧ AmoOk dom s σ i ∧ FPMemOk dom s σ i) ∧
      ∃ D X, SailDecodes E s D ∧ Runs D X ∧ InsRefinesFP i X

theorem StepPreMFP.toStepPreFP {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State}
    {σ : SState} (h : StepPreMFP E dom s σ) (hpc : s.pc.getLsbD 0 = false) :
    StepPreFP E dom s σ where
  fetch := h.fetch
  ins i len hi :=
    let ⟨⟨hm, ha, hfm⟩, rest⟩ := h.ins i len hi
    ⟨⟨⟨hpc, (fetch_evenOffsets hi).1, hm, ha⟩, hfm⟩, rest⟩

theorem stepPreMFP_of_cert32 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = false)
    (hc : Cert32 toSailFPAll (s.read16 (s.pc + 2) ++ s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : MemOk dom s σ i ∧ AmoOk dom s σ i ∧ FPMemOk dom s σ i) :
    StepPreMFP DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).2 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runsFP hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

theorem stepPreMFP_of_cert16 (hres : ResvNop) {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    {i : Instr} {D : instruction} (hrvc : isRVC (s.read16 s.pc) = true)
    (hc : Cert16 toSailFPAll (s.read16 s.pc) i D)
    (hf : FetchOk dom s σ) (hp : MemOk dom s σ i ∧ AmoOk dom s σ i ∧ FPMemOk dom s σ i) :
    StepPreMFP DecEnv dom s σ where
  fetch := hf
  ins i' len hi := by
    obtain ⟨hd, -⟩ := (user_fetch hi).1 hrvc
    rw [hc.user] at hd; cases hd
    obtain ⟨X, hr, hX⟩ := hc.refines.runsFP hres
    exact ⟨hp, D, X, by simp only [SailDecodes, hrvc]; exact hc.sail, hr, hX⟩

/-- **Whole-run refinement with FP, invariant form.** As `run_refines_fp_dec`, with an even `pc`
required only of the initial state and no even-offset condition. -/
theorem run_refines_fp_inv {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n k : Nat)
    (hinv : InvFP DecEnv dom s₀ σ₀) (h0 : s₀.pc.getLsbD 0 = false)
    (hpre : ∀ s, Reach s₀ s → StepPreMFP DecEnv dom s σ₀) :
    ∃ σ, sailRun (RV64.User.run n s₀).2.1 k σ₀ = .ok () σ ∧
      InvFP DecEnv dom (RV64.User.run n s₀).1 σ ∧ StepCfgFP σ₀ σ :=
  run_refines_fp_dec n k hinv fun s hr => (hpre s hr).toStepPreFP (reach_pc_even h0 hr)

/-- `loop_refines_fp_dec` in invariant form. -/
theorem loop_refines_fp_inv {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n : Nat)
    (hinv : InvFP DecEnv dom s₀ σ₀) (hl : LoopEnv σ₀) (h0 : s₀.pc.getLsbD 0 = false)
    (hpre : ∀ s, Reach s₀ s → StepPreMFP DecEnv dom s σ₀) :
    ∃ i' σ, loop () σ₀ = loopFrom (i', 0) σ ∧
      InvFP DecEnv dom (RV64.User.run n s₀).1 σ ∧ LoopCfgFP σ₀ σ ∧ LoopEnv σ :=
  loop_refines_fp_dec n hinv hl fun s hr => (hpre s hr).toStepPreFP (reach_pc_even h0 hr)

/-! ## The exit inside the main loop -/

/-- After a trap `σ → σ1` and the loop's bookkeeping `σ1 → σ'`, the FP relation still holds. -/
theorem RF.after_tick {s : State} {σ1 σ' : SState} {i : Nat} (h : RF s σ1)
    (ht : if i + 1 = 2 then TickCfg σ1 σ' else σ' = σ1) : RF s σ' := by
  by_cases hi2 : i + 1 = 2
  · simp only [hi2, if_true] at ht; exact h.tframe ht
  · simp only [hi2, if_false] at ht; subst ht; exact h

/-- **`ecall` inside the main loop, with FP.** As `loopStep_ecall`, from `InvFP`; the FP registers
and `fcsr` still agree with the user state after the trap and the loop's bookkeeping. -/
theorem loopStep_ecall_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (i k : Nat)
    (hinv : InvFP E dom s σ) (hl : LoopEnv σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ)
    (hpc0 : s.pc.getLsbD 0 = false) {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ecall, len))
    {D : instruction} (hdec : SailDecodes E s D) (hruns : Runs D (.ECALL ())) :
    ∃ σ1 σ', loopStep () (i, k) σ = .ok (.yield (nextTick i, k)) σ' ∧
      TrapPost σ σ1 s.pc 11#6 0#64 ∧ (if i + 1 = 2 then TickCfg σ1 σ' else σ' = σ1) ∧
      RF s σ' := by
  obtain ⟨σ1, σ', hx, hp, htc⟩ :=
    loopStep_ecall (fun σ σ' h hf => hE σ σ' h hf.toFP) i k hinv.toInv hl ht hf hpc0 hfu hdec hruns
  exact ⟨σ1, σ', hx, hp, htc, (hp.rf hinv.rf).after_tick htc⟩

/-- **`ebreak` inside the main loop, with FP.** As `loopStep_ebreak`, keeping `RF`. -/
theorem loopStep_ebreak_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (i k : Nat)
    (hinv : InvFP E dom s σ) (hl : LoopEnv σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ)
    (hpc0 : s.pc.getLsbD 0 = false) {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ebreak, len))
    {D : instruction} (hdec : SailDecodes E s D) (hruns : Runs D (.EBREAK ())) :
    ∃ σ1 σ', loopStep () (i, k) σ = .ok (.yield (nextTick i, k)) σ' ∧
      TrapPost σ σ1 s.pc 3#6 s.pc ∧ (if i + 1 = 2 then TickCfg σ1 σ' else σ' = σ1) ∧
      RF s σ' := by
  obtain ⟨σ1, σ', hx, hp, htc⟩ :=
    loopStep_ebreak (fun σ σ' h hf => hE σ σ' h hf.toFP) i k hinv.toInv hl ht hf hpc0 hfu hdec hruns
  exact ⟨σ1, σ', hx, hp, htc, (hp.rf hinv.rf).after_tick htc⟩

end RV64.User.SailRefine
