import RISCV.UserSail.Trap
import RISCV.UserSail.Invariants
import Init.Internal.Order.While

/-!
# Sail's top-level main loop

Sail's `loop` (`postlude/step.sail`) is `while not(htif_done) { try_step(step_no, true); bookkeeping;
every plat_insns_per_tick (= 2) iterations tick_clock() }`, compiled to `Lean.Loop.forIn` (a
`partial` `whileM`). We make it reasoned about:

* `instMonadTailEStateM`: `EStateM ε σ` is a `Lean.Order.MonadTail` (pointwise flat order), so
  `Lean.Loop.forIn_eq_of_monadTail` unfolds Sail's `while` one iteration at a time (`loopWhile_eq`).
* `loopStep` is the `while` body copied from the elaborated `loop`; `loop_eq` checks by `rfl` that
  `loop () = loopFrom (0, 0)`, `loopFrom` being `loopWhile` followed by `loop`'s exit-code tail.
* `try_step_wait`: on an active hart `try_step k true = try_step k false` (`exit_wait` only matters
  when waiting), so the existing `step_refines` applies.
* `tick_clock_ok`: `tick_clock` succeeds and changes only `mcycle`, `mtime`, `mip` (`TickCfg`).
* `loopStep_refines`: one loop iteration refines one user step; `loopWhile_refines`,
  `loop_refines_dec`, `loop_refines_inv`: whole runs. The frame `LoopCfg` is `StepCfg` plus
  `mcycle`/`mtime`/`mip`. `LoopEnv` requires `htif_done = false` and the timer registers; it is an
  invariant — `htif_done` is written only by an HTIF `tohost` store, which `NoMMIO` (part of every
  memory access condition) excludes — so the loop never stops early.
* `loopStep_ecall`: at an `ecall` the iteration runs the machine-mode trap (`Trap`) and the loop
  continues in the handler; `loopStep_ebreak` likewise for `ebreak`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1
open Sail LeanRV64D

namespace RV64.User.SailRefine

set_option linter.unusedSimpArgs false

/-! ## `EStateM` is a tail monad -/

instance instMonadTailEStateM {ε σ : Type} [Nonempty ε] [Nonempty σ] : Lean.Order.MonadTail (EStateM ε σ) where
  instCCPO β _ := have : Nonempty (EStateM.Result ε σ β) :=
      ⟨.error Classical.ofNonempty Classical.ofNonempty⟩
    inferInstanceAs
    (Lean.Order.CCPO (σ → Lean.Order.FlatOrder (b := (Classical.ofNonempty : EStateM.Result ε σ β))))
  bind_mono_right {_ _ a f₁ f₂} _ h := by
    intro s
    change Lean.Order.FlatOrder.rel (EStateM.bind a f₁ s) (EStateM.bind a f₂ s)
    simp only [EStateM.bind]
    split
    · exact h _ _
    · exact Lean.Order.FlatOrder.rel.refl

instance : Nonempty SState :=
  ⟨{ regs := ∅, choiceState := (), mem := ∅, tags := (), cycleCount := 0, sailOutput := #[] }⟩

/-- One iteration of Sail's main loop (`loop`, `postlude/step.sail`) as the step function of its
`while`: if `htif_done` is unset, `try_step`, the `step_no`/`cycle_count` bookkeeping and, every
`plat_insns_per_tick` (= 2) iterations, `tick_clock`. Copied from the elaborated `loop`; `loop_eq`
checks (by `rfl`) that it is the same term. -/
noncomputable def loopStep (_ : Unit) (loop_vars : Nat × Nat) : SailM (ForInStep (Nat × Nat)) :=
  bind ((fun (x : Nat × Nat) => match x with
      | (_, _) => bind (LeanRV64D.readReg htif_done) fun d => pure (LeanRV64D.Functions.not d))
      loop_vars) fun c =>
  if c = true then
    match loop_vars with
    | (i, step_no) =>
      bind (try_step step_no true) fun stepped =>
      bind (if stepped = true then
          have step_no := ((fun (x y : Int) => x + y) (↑step_no) 1).toNat
          have _x : Unit :=
            if get_config_print_instr () = true then print_step () else ()
          bind (LeanRV64D.cycle_count ()) fun _ => pure step_no
        else pure step_no) fun step_no =>
      bind (bind (LeanRV64D.readReg htif_done) fun d =>
          if LeanRV64D.Functions.not d = true then
            have i := ((fun (x y : Int) => x + y) (↑i) 1).toNat
            if (i == Int.toNat plat_insns_per_tick) = true then
              bind (tick_clock ()) fun _ => pure 0
            else pure i
          else pure i) fun i =>
      bind (pure (i, step_no)) fun loop_vars => pure (ForInStep.yield loop_vars)
  else pure (ForInStep.done loop_vars)

/-- Sail's main-loop `while`, from loop variables `(i, step_no)`. -/
noncomputable def loopWhile (lv : Nat × Nat) : SailM (Nat × Nat) :=
  forIn Lean.Loop.mk lv loopStep

theorem loop_eq : loop () = (do
    let r ← bind (loopWhile (0, 0)) (fun s => pure s)
    match r with
    | (_, _) => do
      let __do_lift ← LeanRV64D.readReg htif_exit_code
      let exit_val ← pure (BitVec.toNatInt __do_lift)
      have _x : Unit := if (exit_val == 0) = true then print_endline "SUCCESS" else print_int "FAILURE: " exit_val
      pure exit_val.toNat) := by
  rfl

instance : Nonempty (Sail.Error exception) := ⟨.Unreachable⟩

/-- One-step unfolding of Sail's main-loop `while` (via `Lean.Loop.forIn_eq_of_monadTail`). -/
theorem loopWhile_eq (lv : Nat × Nat) :
    loopWhile lv = bind (loopStep () lv) fun r => match r with
      | .done v => pure v
      | .yield v => loopWhile v := by
  unfold loopWhile
  show Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  congr 1; funext r; cases r <;> rfl

/-! ## `tick_clock` -/

/-- Registers Sail's main loop reads beyond the step invariant: `htif_done` is clear (the loop has not
been told to stop), and the timer/counter registers `tick_clock` touches exist. -/
structure LoopEnv (σ : SState) : Prop where
  done : σ.regs.get? htif_done = some false
  mcyclecfg : ∃ v, σ.regs.get? mcyclecfg = some v
  mcycle : ∃ v, σ.regs.get? mcycle = some v
  mtime : ∃ v, σ.regs.get? mtime = some v
  mtimecmp : ∃ v, σ.regs.get? mtimecmp = some v
  menvcfg : ∃ v, σ.regs.get? menvcfg = some v
  stimecmp : ∃ v, σ.regs.get? stimecmp = some v

/-- `σ'` differs from `σ` at most in the timer registers `mcycle`, `mtime`, `mip`, which it has. -/
structure TickCfg (σ σ' : SState) : Prop where
  frame : ∀ reg, reg ≠ mcycle → reg ≠ mtime → reg ≠ mip → σ'.regs.get? reg = σ.regs.get? reg
  mem : σ'.mem = σ.mem
  mcycle : ∃ v, σ'.regs.get? mcycle = some v
  mtime : ∃ v, σ'.regs.get? mtime = some v
  mip : ∃ v, σ'.regs.get? mip = some v

theorem sstc_on (σ : SState) : currentlyEnabled extension.Ext_Sstc σ = .ok true σ := by
  rw [currentlyEnabled]; simp [hartSupports, pure, EStateM.pure]

theorem mip_cb (v : BitVec 64) (σ : SState) : csr_name_write_callback "mip" v σ = .ok () σ := rfl

theorem ite_state {α : Type} {c : Prop} [Decidable c] (f g : SailM α) (σ : SState) :
    (if c then f else g) σ = if c then f σ else g σ := by split <;> rfl

/-- `currentlyEnabled Ext_S` depends only on `misa`. -/
theorem currentlyEnabled_S_misa (m : BitVec 64) : ∃ b, ∀ σ : SState, σ.regs.get? misa = some m →
    currentlyEnabled extension.Ext_S σ = .ok b σ := by
  refine ⟨_get_Misa_S m == 1#1, fun σ hm => ?_⟩
  rw [currentlyEnabled, currentlyEnabled]
  simp [hartSupports, bind, EStateM.bind, pure, EStateM.pure, readReg_of_get hm]

theorem tick_clock_ok {σ : SState} (he : Env σ) (hs : StepEnv σ) (hl : LoopEnv σ) :
    ∃ σ', tick_clock () σ = .ok () σ' ∧ TickCfg σ σ' := by
  obtain ⟨m, hm, -⟩ := he.misa
  obtain ⟨b, hb⟩ := currentlyEnabled_S_misa m
  obtain ⟨c1, h1⟩ := hs.h_mcountinhibit
  obtain ⟨c2, h2⟩ := hl.mcyclecfg
  obtain ⟨c3, h3⟩ := hl.mcycle
  obtain ⟨c4, h4⟩ := hl.mtime
  obtain ⟨c5, h5⟩ := hl.mtimecmp
  obtain ⟨c6, h6⟩ := hl.menvcfg
  obtain ⟨c7, h7⟩ := hl.stimecmp
  obtain ⟨c8, h8⟩ := hs.h_mip
  obtain ⟨c9, h9⟩ := hs.h_meip
  obtain ⟨c10, h10⟩ := hs.h_seip
  generalize hT : tick_clock () σ = r
  simp only [tick_clock, should_inc_mcycle, clint_dispatch, bind, EStateM.bind, pure, EStateM.pure,
    readReg_of_get he.priv, readReg_of_get h1, readReg_of_get h2] at hT
  cases b <;> simp [bind, EStateM.bind, pure, EStateM.pure, ite_state,
      LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
      LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, Std.ExtDHashMap.get?_insert, he.priv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      sstc_on, get_config_print_clint, read_mip, external_interrupts_pending, hb, hm, mip_cb] at hT
  all_goals (repeat' split at hT)
  all_goals (subst hT; refine ⟨_, rfl, ⟨?_, rfl, ?_, ?_, ?_⟩⟩)
  all_goals first
    | (intro reg h1 h2 h3; simp only [Std.ExtDHashMap.get?_insert]; simp [Ne.symm h1, Ne.symm h2, Ne.symm h3])
    | (simp only [Std.ExtDHashMap.get?_insert]; simp [h3])

/-- `exit_wait` only matters for a waiting hart: on an active hart `try_step` ignores it. -/
theorem try_step_wait {σ : SState} (he : Env σ) (hs : StepEnv σ) (k : Nat) (w : Bool) :
    try_step k w σ = try_step k false σ := by
  obtain ⟨b, hb⟩ := should_inc_minstret_ok hs
  have hact1 : ({ σ with regs := σ.regs.insert minstret_increment b } : SState).regs.get? hart_state =
      some (HartState.HART_ACTIVE ()) := by
    rw [Std.ExtDHashMap.get?_insert]; simp; exact hs.h_active
  simp only [try_step, bind, EStateM.bind, hb, ext_pre_step_hook, readReg_of_get he.priv,
    LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    readReg_of_get hact1]

/-! ## The loop frame -/

/-- `σ'` agrees with `σ` on every register except `x1..x31`, `PC`, `nextPC`, `minstret`,
`minstret_increment` (written by `try_step`) and the timer registers `mcycle`, `mtime`, `mip` (written
by `tick_clock`). -/
def LoopCfg (σ σ' : SState) : Prop :=
  ∀ reg, xnum reg = 0 → reg ≠ PC → reg ≠ nextPC → reg ≠ minstret → reg ≠ minstret_increment →
    reg ≠ mcycle → reg ≠ mtime → reg ≠ mip → σ'.regs.get? reg = σ.regs.get? reg

theorem LoopCfg.refl (σ : SState) : LoopCfg σ σ := fun _ _ _ _ _ _ _ _ _ => rfl

theorem LoopCfg.trans {σ σ1 σ2 : SState} (h1 : LoopCfg σ σ1) (h2 : LoopCfg σ1 σ2) : LoopCfg σ σ2 :=
  fun reg a b c d e f g i => (h2 reg a b c d e f g i).trans (h1 reg a b c d e f g i)

theorem StepCfg.loop {σ σ' : SState} (h : StepCfg σ σ') : LoopCfg σ σ' :=
  fun reg a b c d e _ _ _ => h reg a b c d e

theorem TickCfg.loop {σ σ' : SState} (h : TickCfg σ σ') : LoopCfg σ σ' :=
  fun reg _ _ _ _ _ f g i => h.frame reg f g i

set_option hygiene false in
/-- Apply a `LoopCfg` hypothesis `hf` to a concrete register. -/
macro "lcf" : term => `(hf _ rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide))

theorem Env.lframe {σ σ' : SState} (h : Env σ) (hf : LoopCfg σ σ') : Env σ' where
  priv := by rw [lcf]; exact h.priv
  misa := by rw [lcf]; exact h.misa
  seccfg := by rw [lcf]; exact h.seccfg

theorem MemEnv.lframe {σ σ' : SState} (h : MemEnv σ) (hf : LoopCfg σ σ') : MemEnv σ' where
  mstatus := by rw [lcf]; exact h.mstatus
  pmm := by rw [lcf]; exact h.pmm
  pmpcfg := by rw [lcf]; exact h.pmpcfg
  pmpaddr := by rw [lcf]; exact h.pmpaddr
  pma := by rw [lcf]; exact h.pma

theorem StepEnv.lframe {σ σ' : SState} (h : StepEnv σ) (hf : LoopCfg σ σ')
    (hmi : ∃ v, σ'.regs.get? minstret = some v) (hmip : ∃ v, σ'.regs.get? mip = some v) :
    StepEnv σ' where
  h_active := by rw [lcf]; exact h.h_active
  h_mie := by rw [lcf]; exact h.h_mie
  h_mip := hmip
  h_mideleg := by rw [lcf]; exact h.h_mideleg
  h_meip := by rw [lcf]; exact h.h_meip
  h_seip := by rw [lcf]; exact h.h_seip
  h_elp := by rw [lcf]; exact h.h_elp
  h_mcountinhibit := by rw [lcf]; exact h.h_mcountinhibit
  h_minstretcfg := by rw [lcf]; exact h.h_minstretcfg
  h_minstret := hmi

theorem Access.lframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : Access σ a w perm) (hf : LoopCfg σ σ') : Access σ' a w perm where
  width := h.width
  nowrap := h.nowrap
  pma := by unfold PmaOk; rw [lcf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [lcf]; exact hb1, hb2⟩

theorem AtomRegion.lframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : AtomRegion σ a w perm) (hf : LoopCfg σ σ') : AtomRegion σ' a w perm where
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [lcf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [lcf]; exact hb1, hb2⟩

theorem FetchAccess.lframe {σ σ' : SState} {a : BitVec 64} {w : Nat}
    (h : FetchAccess σ a w) (hf : LoopCfg σ σ') : FetchAccess σ' a w where
  width := h.width
  aligned := h.aligned
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [lcf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [lcf]; exact hb1, hb2⟩

theorem InsPre.lframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState} {i : Instr}
    (h : InsPre dom s σ i) (hf : LoopCfg σ σ') : InsPre dom s σ' i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · cases i <;> simp only [MemOk] at h3 ⊢
    case load => exact ⟨h3.1.lframe hf, h3.2⟩
    case store => exact h3.lframe hf
  · cases i <;> simp only [AmoOk] at h4 ⊢
    case amo => exact ⟨h4.1.lframe hf, h4.2⟩
    case lr => exact ⟨h4.1.lframe hf, h4.2⟩
    case sc => exact ⟨h4.1.lframe hf, h4.2⟩

theorem FetchOk.lframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : FetchOk dom s σ) (hf : LoopCfg σ σ') : FetchOk dom s σ' := by
  unfold FetchOk at h ⊢
  by_cases hc : s.pc.toNat % 4 = 0
  · simp only [hc, if_true] at h ⊢; exact ⟨h.1.lframe hf, h.2⟩
  · simp only [hc, if_false] at h ⊢
    exact ⟨h.1.lframe hf, h.2.1, fun hr => ⟨(h.2.2 hr).1.lframe hf, (h.2.2 hr).2⟩⟩

theorem StepPre.lframe {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : StepPre E dom s σ) (hf : LoopCfg σ σ') : StepPre E dom s σ' where
  fetch := h.fetch.lframe hf
  ins i len hi := ⟨(h.ins i len hi).1.lframe hf, (h.ins i len hi).2⟩

theorem DecEnv.lframe {σ σ' : SState} (h : DecEnv σ) (hf : LoopCfg σ σ') : DecEnv σ' :=
  h.frame lcf lcf lcf (fun ms h1 h2 => ⟨ms, by rw [lcf]; exact h1, h2⟩)

theorem LoopEnv.sframe {σ σ' : SState} (h : LoopEnv σ) (hf : StepCfg σ σ') : LoopEnv σ' where
  done := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.done
  mcyclecfg := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.mcyclecfg
  mcycle := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.mcycle
  mtime := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.mtime
  mtimecmp := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.mtimecmp
  menvcfg := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.menvcfg
  stimecmp := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.stimecmp

theorem LoopEnv.tframe {σ σ' : SState} (h : LoopEnv σ) (hf : TickCfg σ σ') : LoopEnv σ' where
  done := by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.done
  mcyclecfg := by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.mcyclecfg
  mcycle := hf.mcycle
  mtime := hf.mtime
  mtimecmp := by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.mtimecmp
  menvcfg := by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.menvcfg
  stimecmp := by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.stimecmp

theorem R.tframe {s : State} {σ σ' : SState} (h : R s σ) (hf : TickCfg σ σ') : R s σ' where
  x r := by
    rw [← h.x r]; unfold xread
    split <;> first | rfl | exact hf.frame _ (by decide) (by decide) (by decide)
  pc := by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.pc

/-- The invariant survives `tick_clock`. -/
theorem Inv.tframe {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState} (h : Inv E dom s σ) (hf : TickCfg σ σ') :
    Inv E dom s σ' where
  rel := h.rel.tframe hf
  env := h.env.lframe hf.loop
  mem := h.mem.lframe hf.loop
  step := h.step.lframe hf.loop (by rw [hf.frame _ (by decide) (by decide) (by decide)]; exact h.step.h_minstret)
    hf.mip
  rmem := by unfold RMem; rw [hf.mem]; exact h.rmem
  extra := hE _ _ h.extra hf.loop

/-! ## One iteration of the main loop -/

/-- The tick counter after an iteration: `i + 1`, reset to `0` when it reaches
`plat_insns_per_tick` (= 2), when `tick_clock` runs. -/
def nextTick (i : Nat) : Nat := if i + 1 = 2 then 0 else i + 1

theorem not_false_eq : LeanRV64D.Functions.not false = true := rfl

/-- **One loop iteration around a `try_step`.** If `htif_done` is clear and `try_step` returns (not
waiting) in `σ1`, the main loop's iteration yields the loop variables `(nextTick i, k)` in `σ1` itself,
or — every second iteration — in `σ1` after `tick_clock` (`TickCfg σ1 σ'`). -/
theorem loopStep_of_try_step {σ σ1 : SState} (i k : Nat) (he : Env σ) (hs : StepEnv σ)
    (hd : σ.regs.get? htif_done = some false) (h1 : try_step k false σ = .ok false σ1)
    (he1 : Env σ1) (hs1 : StepEnv σ1) (hl1 : LoopEnv σ1) :
    ∃ σ', loopStep () (i, k) σ = .ok (.yield (nextTick i, k)) σ' ∧
      (if i + 1 = 2 then TickCfg σ1 σ' else σ' = σ1) := by
  obtain ⟨σ2, ht, htc⟩ := tick_clock_ok he1 hs1 hl1
  have hi : ((fun (x y : Int) => x + y) (↑i) 1).toNat = i + 1 := by simp
  by_cases hi2 : i + 1 = 2
  · refine ⟨σ2, ?_, by simp only [hi2, if_true]; exact htc⟩
    simp [loopStep, bind, EStateM.bind, readReg_of_get hd, not_false_eq, try_step_wait he hs, h1,
      readReg_of_get hl1.done, hi, hi2, plat_insns_per_tick, ht, pure, EStateM.pure, nextTick]
  · have hi1 : ¬ i = 1 := by omega
    refine ⟨σ1, ?_, by simp only [hi2, if_false]⟩
    simp [hi1, loopStep, bind, EStateM.bind, readReg_of_get hd, not_false_eq, try_step_wait he hs, h1,
      readReg_of_get hl1.done, hi, hi2, plat_insns_per_tick, pure, EStateM.pure, nextTick]

/-- **Loop-iteration refinement.** One iteration of Sail's main loop — `try_step`, the `step_no`
bookkeeping and, every second iteration, `tick_clock` — refines one user step: from a state satisfying
the invariant, the loop environment and the step precondition, it yields `(nextTick i, k)` in a state
that again satisfies the invariant (for the user's next state) and the loop environment. -/
theorem loopStep_refines {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s s' : State} {σ : SState} (i k : Nat)
    (hinv : Inv E dom s σ) (hl : LoopEnv σ) (hpre : StepPre E dom s σ)
    (hstep : RV64.User.step s = .ok s') :
    ∃ σ', loopStep () (i, k) σ = .ok (.yield (nextTick i, k)) σ' ∧ Inv E dom s' σ' ∧
      LoopCfg σ σ' ∧ LoopEnv σ' := by
  obtain ⟨σ1, h1, hinv1, hc1⟩ :=
    step_refines (fun σ σ' h hf => hE σ σ' h hf.loop) k hinv hpre hstep
  have hl1 := hl.sframe hc1
  obtain ⟨σ', hx, ht⟩ := loopStep_of_try_step i k hinv.env hinv.step hl.done h1 hinv1.env hinv1.step hl1
  refine ⟨σ', hx, ?_⟩
  by_cases hi2 : i + 1 = 2
  · simp only [hi2, if_true] at ht
    exact ⟨hinv1.tframe hE ht, hc1.loop.trans ht.loop, hl1.tframe ht⟩
  · simp only [hi2, if_false] at ht
    subst ht
    exact ⟨hinv1, hc1.loop, hl1⟩

/-! ## The main loop over a whole run -/

theorem loopWhile_yield {lv lv' : Nat × Nat} {σ σ' : SState}
    (h : loopStep () lv σ = .ok (.yield lv') σ') : loopWhile lv σ = loopWhile lv' σ' := by
  rw [loopWhile_eq]
  simp only [bind, EStateM.bind, h]

theorem loopWhile_go_refines {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (hpre : ∀ s, Reach s₀ s → StepPre E dom s σ₀) :
    ∀ (n j i k : Nat) (s : State) (σ : SState), Reach s₀ s → Inv E dom s σ → LoopEnv σ →
      LoopCfg σ₀ σ → ∃ i' σ', loopWhile (i, k) σ = loopWhile (i', k) σ' ∧
        Inv E dom (RV64.User.run.go n j s).1 σ' ∧ LoopCfg σ₀ σ' ∧ LoopEnv σ' := by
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
        loopStep_refines hE i k hinv hl ((hpre s hreach).lframe hc) hst
      obtain ⟨i', σ2, h2, hinv2, hc2, hl2⟩ :=
        ih (j + 1) (nextTick i) k s' σ1 (hreach.step hst) hinv1 hl1 (hc.trans hc1)
      exact ⟨i', σ2, (loopWhile_yield h1).trans h2, hinv2, hc2, hl2⟩

/-- **Main-loop refinement.** Sail's main-loop `while` (`loopWhile`, which `loop` runs from `(0, 0)`:
`loop_eq`), started in a state `σ₀` satisfying the invariant and the loop environment (in particular
`htif_done` clear), executes the user model's run `run n s₀` step for step: after the run's successful
steps it is again at the top of the loop, in a state related to the user's final state, with
`htif_done` still clear — it never stops early. The loop frame `LoopCfg` adds the timer registers
`mcycle`, `mtime`, `mip` to `try_step`'s `StepCfg`. -/
theorem loopWhile_refines {E : SState → Prop} (hE : ∀ σ σ', E σ → LoopCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n i k : Nat)
    (hinv : Inv E dom s₀ σ₀) (hl : LoopEnv σ₀) (hpre : ∀ s, Reach s₀ s → StepPre E dom s σ₀) :
    ∃ i' σ, loopWhile (i, k) σ₀ = loopWhile (i', k) σ ∧
      Inv E dom (RV64.User.run n s₀).1 σ ∧ LoopCfg σ₀ σ ∧ LoopEnv σ :=
  loopWhile_go_refines hE hpre n 0 i k s₀ σ₀ Reach.refl hinv hl (LoopCfg.refl _)

/-- The tail of `loop` after its `while`: read `htif_exit_code`, print, return it. -/
noncomputable def loopFrom (lv : Nat × Nat) : SailM Nat := do
  let r ← bind (loopWhile lv) (fun s => pure s)
  match r with
  | (_, _) => do
    let __do_lift ← LeanRV64D.readReg htif_exit_code
    let exit_val ← pure (BitVec.toNatInt __do_lift)
    have _x : Unit := if (exit_val == 0) = true then print_endline "SUCCESS" else print_int "FAILURE: " exit_val
    pure exit_val.toNat

theorem loop_eq_loopFrom : loop () = loopFrom (0, 0) := loop_eq

theorem loopFrom_congr {lv lv' : Nat × Nat} {σ σ' : SState} (h : loopWhile lv σ = loopWhile lv' σ') :
    loopFrom lv σ = loopFrom lv' σ' := by
  simp only [loopFrom, bind, EStateM.bind, h]

/-- **Sail's `loop` refines a user run.** Running Sail's top-level `loop ()` from `σ₀` is the same as
resuming it, at the top of its `while`, from a state `σ` related to the user's final state
`(run n s₀).1` (and with `htif_done` still clear). -/
theorem loop_refines_dec {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n : Nat)
    (hinv : Inv DecEnv dom s₀ σ₀) (hl : LoopEnv σ₀)
    (hpre : ∀ s, Reach s₀ s → StepPre DecEnv dom s σ₀) :
    ∃ i' σ, loop () σ₀ = loopFrom (i', 0) σ ∧
      Inv DecEnv dom (RV64.User.run n s₀).1 σ ∧ LoopCfg σ₀ σ ∧ LoopEnv σ := by
  obtain ⟨i', σ, h, hinv', hc, hl'⟩ :=
    loopWhile_refines (fun _ _ h hf => h.lframe hf) n 0 0 hinv hl hpre
  exact ⟨i', σ, by rw [loop_eq_loopFrom]; exact loopFrom_congr h, hinv', hc, hl'⟩

/-- `loop_refines_dec` with the invariant-form precondition of `run_refines_inv`: an even `pc` only
at `s₀`, and `StepPreM` (no `pc`-parity / even-offset conditions) at every reachable state. -/
theorem loop_refines_inv {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n : Nat)
    (hinv : Inv DecEnv dom s₀ σ₀) (hl : LoopEnv σ₀) (h0 : s₀.pc.getLsbD 0 = false)
    (hpre : ∀ s, Reach s₀ s → StepPreM DecEnv dom s σ₀) :
    ∃ i' σ, loop () σ₀ = loopFrom (i', 0) σ ∧
      Inv DecEnv dom (RV64.User.run n s₀).1 σ ∧ LoopCfg σ₀ σ ∧ LoopEnv σ :=
  loop_refines_dec n hinv hl fun s hr => (hpre s hr).toStepPre (reach_pc_even h0 hr)

theorem loopFrom_yield {i k i' : Nat} {σ σ' : SState}
    (h : loopStep () (i, k) σ = .ok (.yield (i', k)) σ') : loopFrom (i, k) σ = loopFrom (i', k) σ' :=
  loopFrom_congr (loopWhile_yield h)

theorem TrapEnv.lframe {σ σ' : SState} (h : TrapEnv σ) (hf : LoopCfg σ σ') : TrapEnv σ' where
  medeleg := by rw [lcf]; exact h.medeleg
  mcause := by rw [lcf]; exact h.mcause
  mtvec := by rw [lcf]; exact h.mtvec

/-! ## The exit inside the main loop -/

set_option hygiene false in
/-- Apply a `TrapPost` frame `g` to a concrete register. -/
macro "tg" : term => `(g _ (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide))

/-- **`ecall` inside the main loop.** At an `ecall`, the loop iteration runs Sail's machine-mode trap
(`TrapPost`, as in `trap_ecall`) and, every second iteration, `tick_clock`; it yields
`(nextTick i, k)` — the loop continues, now in the program's trap handler at `mtvec`. -/
theorem loopStep_ecall {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (i k : Nat)
    (hinv : Inv E dom s σ) (hl : LoopEnv σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ)
    (hpc0 : s.pc.getLsbD 0 = false) {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ecall, len))
    {D : instruction} (hdec : SailDecodes E s D) (hruns : Runs D (.ECALL ())) :
    ∃ σ1 σ', loopStep () (i, k) σ = .ok (.yield (nextTick i, k)) σ' ∧
      TrapPost σ σ1 s.pc 11#6 0#64 ∧ (if i + 1 = 2 then TickCfg σ1 σ' else σ' = σ1) := by
  obtain ⟨-, σ1, h1, hp, -, -⟩ := trap_ecall hE k hinv ht hf hpc0 hfu hdec hruns
  have g := hp.frame
  have he1 : Env σ1 := ⟨by rw [tg]; exact hinv.env.priv, by rw [tg]; exact hinv.env.misa,
    by rw [tg]; exact hinv.env.seccfg⟩
  have hs := hinv.step
  have hs1 : StepEnv σ1 := ⟨by rw [tg]; exact hs.h_active, by rw [tg]; exact hs.h_mie,
    by rw [tg]; exact hs.h_mip, by rw [tg]; exact hs.h_mideleg, by rw [tg]; exact hs.h_meip,
    by rw [tg]; exact hs.h_seip, by rw [tg]; exact hs.h_elp, by rw [tg]; exact hs.h_mcountinhibit,
    by rw [tg]; exact hs.h_minstretcfg, by rw [tg]; exact hs.h_minstret⟩
  have hl1 : LoopEnv σ1 := ⟨by rw [tg]; exact hl.done, by rw [tg]; exact hl.mcyclecfg,
    by rw [tg]; exact hl.mcycle, by rw [tg]; exact hl.mtime, by rw [tg]; exact hl.mtimecmp,
    by rw [tg]; exact hl.menvcfg, by rw [tg]; exact hl.stimecmp⟩
  obtain ⟨σ', hx, htc⟩ := loopStep_of_try_step i k hinv.env hs hl.done h1 he1 hs1 hl1
  exact ⟨σ1, σ', hx, hp, htc⟩

/-- **`ebreak` inside Sail's loop.** As `loopStep_ecall`, with `mcause = 3` and `mtval = pc`. -/
theorem loopStep_ebreak {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (i k : Nat)
    (hinv : Inv E dom s σ) (hl : LoopEnv σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ)
    (hpc0 : s.pc.getLsbD 0 = false) {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ebreak, len))
    {D : instruction} (hdec : SailDecodes E s D) (hruns : Runs D (.EBREAK ())) :
    ∃ σ1 σ', loopStep () (i, k) σ = .ok (.yield (nextTick i, k)) σ' ∧
      TrapPost σ σ1 s.pc 3#6 s.pc ∧ (if i + 1 = 2 then TickCfg σ1 σ' else σ' = σ1) := by
  obtain ⟨-, σ1, h1, hp, -, -⟩ := trap_ebreak hE k hinv ht hf hpc0 hfu hdec hruns
  have g := hp.frame
  have he1 : Env σ1 := ⟨by rw [tg]; exact hinv.env.priv, by rw [tg]; exact hinv.env.misa,
    by rw [tg]; exact hinv.env.seccfg⟩
  have hs := hinv.step
  have hs1 : StepEnv σ1 := ⟨by rw [tg]; exact hs.h_active, by rw [tg]; exact hs.h_mie,
    by rw [tg]; exact hs.h_mip, by rw [tg]; exact hs.h_mideleg, by rw [tg]; exact hs.h_meip,
    by rw [tg]; exact hs.h_seip, by rw [tg]; exact hs.h_elp, by rw [tg]; exact hs.h_mcountinhibit,
    by rw [tg]; exact hs.h_minstretcfg, by rw [tg]; exact hs.h_minstret⟩
  have hl1 : LoopEnv σ1 := ⟨by rw [tg]; exact hl.done, by rw [tg]; exact hl.mcyclecfg,
    by rw [tg]; exact hl.mcycle, by rw [tg]; exact hl.mtime, by rw [tg]; exact hl.mtimecmp,
    by rw [tg]; exact hl.menvcfg, by rw [tg]; exact hl.stimecmp⟩
  obtain ⟨σ', hx, htc⟩ := loopStep_of_try_step i k hinv.env hs hl.done h1 he1 hs1 hl1
  exact ⟨σ1, σ', hx, hp, htc⟩

end RV64.User.SailRefine
