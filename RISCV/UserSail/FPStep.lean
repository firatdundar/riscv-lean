import RISCV.UserSail.Run
import RISCV.UserSail.FPMem

/-!
# Step and run refinement with floating point

The FP-aware counterpart of `Step`/`Run`. The relation additionally ties the user model's `f`
registers and `fflags`/`frm` to Sail's `f0..f31` and `fcsr` (`RF`), the environment additionally
asks `FPEnv` (`mstatus.FS ≠ Off`, `misa.F = misa.D = 1`), and the frame `StepCfgFP` lets a step also
change `f0..f31`, `fcsr` and — only by marking it FP-dirty (`FS := Dirty`, `SD := 1`) — `mstatus`.

Every instruction class is covered by the contract `InsRefinesFP`: the non-FP classes of `Step`
(`insRefines_of`), the F/D register instructions and FP CSRs (`toSailFP`, `FP`) and the FP loads and
stores (`toSailFPMem`, `FPMem`).

Like `FP`, this file needs Sail patched with `deaxiomatize_sail.py --shared --fix-flen`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

set_option linter.unusedSimpArgs false

/-! ## The FP step frame -/

/-- `σ'` agrees with `σ` on every register except `x1..x31`, `f0..f31`, `PC`, `nextPC`, `minstret`,
`minstret_increment`, `fcsr` and `mstatus`, and `mstatus` is at most marked FP-dirty. -/
def StepCfgFP (σ σ' : SState) : Prop :=
  (∀ reg, xnum reg = 0 → fnum reg = 0 → reg ≠ PC → reg ≠ nextPC → reg ≠ minstret →
    reg ≠ minstret_increment → reg ≠ fcsr → reg ≠ mstatus → σ'.regs.get? reg = σ.regs.get? reg) ∧
  MstStep σ σ'

theorem StepCfgFP.refl (σ : SState) : StepCfgFP σ σ := ⟨fun _ _ _ _ _ _ _ _ _ => rfl, MstStep.refl σ⟩

theorem StepCfgFP.trans {σ σ1 σ2 : SState} (h1 : StepCfgFP σ σ1) (h2 : StepCfgFP σ1 σ2) :
    StepCfgFP σ σ2 :=
  ⟨fun reg a b c d e f g k => (h2.1 reg a b c d e f g k).trans (h1.1 reg a b c d e f g k),
    h1.2.trans h2.2⟩

theorem StepCfg.toFP {σ σ' : SState} (h : StepCfg σ σ') : StepCfgFP σ σ' :=
  ⟨fun reg a _ c d e f _ _ => h reg a c d e f,
    (MstStep.refl σ).of_eq (h _ rfl (by decide) (by decide) (by decide) (by decide))⟩

theorem SameCfgFP.toStep {σ σ' : SState} (h : SameCfgFP σ σ') (hs : MstStep σ σ') :
    StepCfgFP σ σ' :=
  ⟨fun reg a b c d _ _ g k => h reg a b c d g k, hs⟩

/-- Apply `StepCfgFP` to a configuration register (all side conditions by `decide`). -/
macro "fpcfg " h:term : term =>
  `(($h).1 _ rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem Env.fpframe {σ σ' : SState} (h : Env σ) (hf : StepCfgFP σ σ') : Env σ' where
  priv := by rw [fpcfg hf]; exact h.priv
  misa := by rw [fpcfg hf]; exact h.misa
  seccfg := by rw [fpcfg hf]; exact h.seccfg

theorem MemEnv.fpframe {σ σ' : SState} (h : MemEnv σ) (hf : StepCfgFP σ σ') : MemEnv σ' where
  mstatus := MstStep.mprv0 h.mstatus hf.2
  pmm := by rw [fpcfg hf]; exact h.pmm
  pmpcfg := by rw [fpcfg hf]; exact h.pmpcfg
  pmpaddr := by rw [fpcfg hf]; exact h.pmpaddr
  pma := by rw [fpcfg hf]; exact h.pma

theorem FPEnv.fpframe {σ σ' : SState} (h : FPEnv σ) (hf : StepCfgFP σ σ') : FPEnv σ' where
  mstatus := by
    obtain ⟨m, hm, hfs⟩ := h.mstatus
    rcases hf.2 m hm with h' | h'
    · exact ⟨m, h', hfs⟩
    · exact ⟨mstDirty m, h', mstDirty_FS m⟩
  misa := by rw [fpcfg hf]; exact h.misa

theorem StepEnv.fpframe {σ σ' : SState} (h : StepEnv σ) (hf : StepCfgFP σ σ')
    (hmi : ∃ v, σ'.regs.get? minstret = some v) : StepEnv σ' where
  h_active := by rw [fpcfg hf]; exact h.h_active
  h_mie := by rw [fpcfg hf]; exact h.h_mie
  h_mip := by rw [fpcfg hf]; exact h.h_mip
  h_mideleg := by rw [fpcfg hf]; exact h.h_mideleg
  h_meip := by rw [fpcfg hf]; exact h.h_meip
  h_seip := by rw [fpcfg hf]; exact h.h_seip
  h_elp := by rw [fpcfg hf]; exact h.h_elp
  h_mcountinhibit := by rw [fpcfg hf]; exact h.h_mcountinhibit
  h_minstretcfg := by rw [fpcfg hf]; exact h.h_minstretcfg
  h_minstret := hmi

theorem Access.fpframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : Access σ a w perm) (hf : StepCfgFP σ σ') : Access σ' a w perm where
  width := h.width
  nowrap := h.nowrap
  pma := by unfold PmaOk; rw [fpcfg hf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [fpcfg hf]; exact hb1, hb2⟩

theorem AtomRegion.fpframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : AtomRegion σ a w perm) (hf : StepCfgFP σ σ') : AtomRegion σ' a w perm where
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [fpcfg hf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [fpcfg hf]; exact hb1, hb2⟩

theorem FetchAccess.fpframe {σ σ' : SState} {a : BitVec 64} {w : Nat}
    (h : FetchAccess σ a w) (hf : StepCfgFP σ σ') : FetchAccess σ' a w where
  width := h.width
  aligned := h.aligned
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [fpcfg hf]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [fpcfg hf]; exact hb1, hb2⟩

/-- The per-instruction preconditions: those of `Step` (`InsPre`) and those of FP loads/stores. -/
def InsPreFP (dom : BitVec 64 → Prop) (s : State) (σ : SState) (i : Instr) : Prop :=
  InsPre dom s σ i ∧ FPMemOk dom s σ i

theorem InsPreFP.fpframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState} {i : Instr}
    (h : InsPreFP dom s σ i) (hf : StepCfgFP σ σ') : InsPreFP dom s σ' i := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨h1, h2, ?_, ?_⟩, ?_⟩
  · cases i <;> simp only [MemOk] at h3 ⊢
    case load => exact ⟨h3.1.fpframe hf, h3.2⟩
    case store => exact h3.fpframe hf
  · cases i <;> simp only [AmoOk] at h4 ⊢
    case amo => exact ⟨h4.1.fpframe hf, h4.2⟩
    case lr => exact ⟨h4.1.fpframe hf, h4.2⟩
    case sc => exact ⟨h4.1.fpframe hf, h4.2⟩
  · cases i <;> simp only [FPMemOk] at h5 ⊢
    case fload => exact ⟨h5.1.fpframe hf, h5.2⟩
    case fstore => exact h5.fpframe hf

theorem FetchOk.fpframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : FetchOk dom s σ) (hf : StepCfgFP σ σ') : FetchOk dom s σ' := by
  unfold FetchOk at h ⊢
  by_cases hc : s.pc.toNat % 4 = 0
  · simp only [hc, if_true] at h ⊢; exact ⟨h.1.fpframe hf, h.2⟩
  · simp only [hc, if_false] at h ⊢
    exact ⟨h.1.fpframe hf, h.2.1, fun hr => ⟨(h.2.2 hr).1.fpframe hf, (h.2.2 hr).2⟩⟩

/-! ## The per-instruction contract -/

/-- **Contract (FP).** Started in related states (integer and FP registers, `fcsr`, memory on
`dom`) satisfying the environments and `InsPreFP`, the user step `exec i` is matched by Sail
executing `X` once; only `x1..x31`, `f0..f31`, `PC`, `nextPC`, `fcsr`, memory and the FP-dirty bits of
`mstatus` change. -/
def InsRefinesFP (i : Instr) (X : instruction) : Prop :=
  ∀ (len : Int) (dom : BitVec 64 → Prop) (s s' : State) (σ : SState), R s σ → RF s σ → Env σ →
    FPEnv σ → MemEnv σ → RMem dom s σ → InsPreFP dom s σ i → exec i (BitVec.ofInt 64 len) s = .ok s' →
    ∃ σ', sailExecute1 X len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ RF s' σ' ∧ RMem dom s' σ' ∧
      SameCfgFP σ σ' ∧ MstStep σ σ'

/-- `exec i` leaves the FP state of the user model alone. -/
def KeepsFP (i : Instr) : Prop :=
  ∀ len s s', exec i len s = .ok s' → s'.f = s.f ∧ s'.fflags = s.fflags ∧ s'.frm = s.frm

theorem RF.sameCfg {s s' : State} {σ σ' : SState} (h : RF s σ) (hc : SameCfg σ σ')
    (hf : s'.f = s.f) (hfl : s'.fflags = s.fflags) (hfrm : s'.frm = s.frm) : RF s' σ' where
  f r := by
    rw [show s'.getF r = s.getF r by simp only [State.getF, hf]]
    rw [← h.f r]
    apply fread_congr
    rintro _ rfl
    exact hc _ (xnum_fidx r) (by decide +revert) (by decide +revert)
  fcsr := by
    rw [hc _ rfl (by decide) (by decide), show fcsrOf s' = fcsrOf s by simp only [fcsrOf, hfl, hfrm]]
    exact h.fcsr

/-- A non-FP contract (`Step.InsRefines`) of an instruction that keeps the FP state is an FP one. -/
theorem InsRefines.toFP {i : Instr} {X : instruction} (h : InsRefines i X) (hk : KeepsFP i) :
    InsRefinesFP i X := by
  intro len dom s s' σ hR hF he _ hm hr hpre hs
  obtain ⟨σ', hx, hR', hr', hc⟩ := h len dom s s' σ hR he hm hr hpre.1 hs
  obtain ⟨hf, hfl, hfrm⟩ := hk _ _ _ hs
  exact ⟨σ', hx, hR', hF.sameCfg hc hf hfl hfrm, hr', hc.toFP,
    (MstStep.refl σ).of_eq (hc _ rfl (by decide) (by decide))⟩

/-- `sailExecute1` for an FP register instruction (`FPStepE`). -/
theorem sailExecute1_fp {ins : instruction} {g : State → Option State} (hst : FPStepE ins g)
    {s s' : State} (hg : g s = some s') (hpc : s'.pc = s.pc) (len : Int) {σ : SState}
    (h : R s σ) (hf : RF s σ) (he : Env σ) (hfe : FPEnv σ) :
    ∃ σ', sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' ∧
      R (s'.next (BitVec.ofInt 64 len)) σ' ∧ RF (s'.next (BitVec.ofInt 64 len)) σ' ∧
      σ'.mem = σ.mem ∧ SameCfgFP σ σ' ∧ MstStep σ σ' := by
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) }
  have h1 : R s σ1 := h.insert_other rfl (by decide) _
  have hf1 : RF s σ1 := hf.insert rfl (by decide) _
  have hfe1 : FPEnv σ1 := hfe.insert (by decide) (by decide) _
  have hst1 := hst s σ1 h1 hf1 (he.frame (SameCfg.insert_nextPC σ _)) hfe1
  rw [hg] at hst1
  obtain ⟨σ2, hx, I⟩ := hst1
  have hn : σ2.regs.get? nextPC = some (Sail.BitVec.addInt s.pc len) := by
    rw [I.npc]; simp [σ1]
  refine ⟨{ σ2 with regs := σ2.regs.insert PC (Sail.BitVec.addInt s.pc len) }, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [sailExecute1, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hn]
  · constructor
    · intro r
      rw [xread_insert_other r rfl]
      exact I.x.x r
    · simp [Sail.BitVec.addInt, State.next, hpc]
  · exact (I.f.insert rfl (by decide) _).next _
  · simp [I.mem, σ1]
  · exact ((SameCfg.insert_nextPC σ _).toFP.trans I.cfg).trans (SameCfg.insert_PC σ2 _).toFP
  · exact ((MstStep.refl σ).of_eq (get_insert_ne (by decide) _)).trans
      (I.mst.of_eq (get_insert_ne (by decide) _))

theorem insRefinesFP_fp {i : Instr} {X : instruction} (hi : toSailFP i = some X) :
    InsRefinesFP i X := by
  intro len dom s s' σ hR hF he hfe _ hr _ hs
  obtain ⟨g, hst, hex, hkeep⟩ := toSailFP_step hi
  rw [hex] at hs
  cases hg : g s with
  | none => rw [hg] at hs; cases hs
  | some t =>
    rw [hg] at hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    obtain ⟨hpc, hmem⟩ := hkeep s t hg
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := sailExecute1_fp hst hg hpc len hR hF he hfe
    refine ⟨σ', h1, h2, h3, fun x hx => ?_, h5, h6⟩
    rw [h4, show (t.next (BitVec.ofInt 64 len)).mem = s.mem from hmem]; exact hr x hx

theorem insRefinesFP_fpmem {i : Instr} {X : instruction} (hi : toSailFPMem i = some X) :
    InsRefinesFP i X := by
  intro len dom s s' σ hR hF he hfe hm hr hpre hs
  obtain ⟨σ', -, h2, h3, -, -, -, h7, h8, h9, h10⟩ :=
    exec_refines_fpmem hi len hR hF he hfe hm hr hpre.2 hs
  exact ⟨σ', h10, h2, h3, h7, h8, h9⟩

/-! ### The non-FP instructions keep the FP state -/

theorem keepsFP_of_refinable {i : Instr} {X : instruction} (h : Refinable i X) : KeepsFP i := by
  intro len s s' hs
  rcases h with h | h | ⟨aq, rl, h⟩ | ⟨hi, _⟩
  · cases i <;> simp only [toSail, reduceCtorEq] at h <;>
      simp only [exec, pure, Except.pure, Except.ok.injEq] at hs <;>
      (try split at hs) <;> (try simp only [Except.ok.injEq] at hs) <;>
      (try subst hs) <;> (try simp [State.setX, State.next]) <;> (try split <;> simp) <;>
      (try cases hs)
  · cases i <;> simp only [toSailMem, reduceCtorEq] at h <;>
      simp only [exec, pure, Except.pure, Except.ok.injEq] at hs <;> subst hs
    · simp only [State.setX, State.next]; split <;> simp
    · rename_i op _ _ _
      cases op <;> simp [storeValue, State.next, State.write64, State.write32, State.write16,
        State.write8]
  · cases i <;> simp only [toSailAmo, reduceCtorEq] at h <;> simp only [exec] at hs <;>
      (repeat' split at hs) <;> (try simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at hs) <;>
      (try simp only [pure, Except.pure, Except.ok.injEq] at hs) <;> (try subst hs) <;>
      simp [State.setX, State.next, State.write64, State.write32, State.write16, State.write8] <;>
      (try split <;> simp)
  · rcases hi with rfl | rfl <;> simp only [exec, pure, Except.pure, Except.ok.injEq] at hs <;>
      subst hs <;> simp [State.next]

/-- The Sail instructions known to refine a user instruction `i`, FP included. -/
def RefinableFP (i : Instr) (X : instruction) : Prop :=
  Refinable i X ∨ toSailFP i = some X ∨ toSailFPMem i = some X

theorem insRefinesFP_of (hres : ResvNop) {i : Instr} {X : instruction} (h : RefinableFP i X) :
    InsRefinesFP i X := by
  rcases h with h | h | h
  · exact (insRefines_of hres h).toFP (keepsFP_of_refinable h)
  · exact insRefinesFP_fp h
  · exact insRefinesFP_fpmem h

/-! ## One step -/

/-- The Sail-side invariant of a run with FP: `Step.Inv` plus the FP relation and environment. -/
structure InvFP (E : SState → Prop) (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Prop where
  rel : R s σ
  rf : RF s σ
  env : Env σ
  fenv : FPEnv σ
  mem : MemEnv σ
  step : StepEnv σ
  rmem : RMem dom s σ
  extra : E σ

theorem InvFP.toInv {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ : SState}
    (h : InvFP E dom s σ) : Inv E dom s σ := ⟨h.rel, h.env, h.mem, h.step, h.rmem, h.extra⟩

/-- What one step needs beyond the invariant (cf. `StepPre`), with the FP contract. -/
structure StepPreFP (E : SState → Prop) (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Prop where
  fetch : FetchOk dom s σ
  ins : ∀ i len, RV64.User.fetch s = some (i, len) →
    InsPreFP dom s σ i ∧ ∃ D X, SailDecodes E s D ∧ Runs D X ∧ InsRefinesFP i X

theorem StepPreFP.fpframe {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : StepPreFP E dom s σ) (hf : StepCfgFP σ σ') : StepPreFP E dom s σ' where
  fetch := h.fetch.fpframe hf
  ins i len hi := ⟨(h.ins i len hi).1.fpframe hf, (h.ins i len hi).2⟩

/-- **Step refinement with FP.** If the user model takes a step `s → s'`, then Sail's `try_step`,
started in a state satisfying `InvFP` and the step preconditions, retires (returns `false`) in a
state related to `s'` (integer and FP registers, `fcsr`, memory on `dom`) that again satisfies
`InvFP`. -/
theorem step_refines_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s s' : State} {σ : SState} (k : Nat)
    (hinv : InvFP E dom s σ) (hpre : StepPreFP E dom s σ) (hstep : RV64.User.step s = .ok s') :
    ∃ σ', try_step k false σ = .ok false σ' ∧ InvFP E dom s' σ' ∧ StepCfgFP σ σ' := by
  obtain ⟨h, hF, he, hfe, hm, hs, hr, hEσ⟩ := hinv
  unfold RV64.User.step at hstep
  cases hfu : RV64.User.fetch s with
  | none => rw [hfu] at hstep; simp [throw, throwThe, MonadExceptOf.throw, Except.instMonad] at hstep
  | some p =>
  obtain ⟨i, len⟩ := p
  rw [hfu] at hstep
  simp only at hstep
  obtain ⟨hip, D, X, hdec, hruns, href⟩ := hpre.ins i len hfu
  have hpc0 := hip.1.1
  -- the minstret_increment write
  obtain ⟨b, hb⟩ := should_inc_minstret_ok hs
  let σ1 : SState := { σ with regs := σ.regs.insert minstret_increment b }
  have hc1 : StepCfg σ σ1 := StepCfg.insert b (Or.inr rfl)
  have h1 : R s σ1 := h.insert_other (reg := minstret_increment) rfl (by decide) b
  have hF1 : RF s σ1 := hF.insert (reg := minstret_increment) rfl (by decide) b
  have he1 := he.sframe hc1
  have hfe1 : FPEnv σ1 := hfe.insert (reg := minstret_increment) (by decide) (by decide) b
  have hm1 := hm.sframe hc1
  obtain ⟨c0, hc0⟩ := hs.h_minstret
  have hmi1 : σ1.regs.get? minstret = some c0 := by
    simp only [σ1]; rw [Std.ExtDHashMap.get?_insert]; simp; exact hc0
  have hs1 := hs.sframe hc1 ⟨c0, hmi1⟩
  have hr1 : RMem dom s σ1 := hr
  have hE1 := hE _ _ hEσ hc1.toFP
  have hpre1 := hpre.fpframe hc1.toFP
  have hip1 := hip.fpframe hc1.toFP
  have hinc1 : σ1.regs.get? minstret_increment = some b := by
    simp only [σ1]; rw [Std.ExtDHashMap.get?_insert]; simp
  have hfetch := fetch_ok h1 he1 hm1 hr1 hpc0 hpre1.fetch
  have hpcv := h1.pc
  -- common tail: from `run_hart_active` to `try_step`
  have tail : ∀ (ib : BitVec 32) (σm σ2 : SState),
      run_hart_active k σ1 = .ok (.Step_Execute (RETIRE_SUCCESS, ib)) σm →
      tick_pc () σm = .ok () σ2 → SameCfgFP σ1 σ2 → MstStep σ1 σ2 → R s' σ2 → RF s' σ2 →
      RMem dom s' σ2 →
      ∃ σ', try_step k false σ = .ok false σ' ∧ InvFP E dom s' σ' ∧ StepCfgFP σ σ' := by
    intro ib σm σ2 hrun htick hc2 hs2 hR2 hF2 hr2
    obtain ⟨htf, htm⟩ := tick_pc_frame htick
    have hact2 : σ2.regs.get? hart_state = some (HartState.HART_ACTIVE ()) := by
      rw [hc2 hart_state rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact hs1.h_active
    have hactm : σm.regs.get? hart_state = some (HartState.HART_ACTIVE ()) := by
      rw [← htf hart_state (by decide)]; exact hact2
    have hinc2 : σ2.regs.get? minstret_increment = some b := by
      rw [hc2 minstret_increment rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact hinc1
    have hmi2 : σ2.regs.get? minstret = some c0 := by
      rw [hc2 minstret rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact hmi1
    have hc3 : StepCfg σ2 (bumpInstret b c0 σ2) := by
      unfold bumpInstret; split
      · exact StepCfg.insert _ (Or.inl rfl)
      · exact StepCfg.refl _
    have hcf : StepCfgFP σ (bumpInstret b c0 σ2) :=
      (hc1.toFP.trans (hc2.toStep hs2)).trans hc3.toFP
    refine ⟨bumpInstret b c0 σ2, try_step_ok k he hs hb hrun hactm htick hinc2 hmi2, ?_, hcf⟩
    refine ⟨?_, ?_, he.fpframe hcf, hfe.fpframe hcf, hm.fpframe hcf, hs.fpframe hcf ?_, ?_,
      hE _ _ hEσ hcf⟩
    · unfold bumpInstret; split
      · exact hR2.insert_other rfl (by decide) _
      · exact hR2
    · unfold bumpInstret; split
      · exact hF2.insert rfl (by decide) _
      · exact hF2
    · unfold bumpInstret; split
      · exact ⟨Sail.BitVec.addInt c0 1, by rw [Std.ExtDHashMap.get?_insert]; simp⟩
      · exact ⟨c0, hmi2⟩
    · unfold bumpInstret; split
      · exact hr2
      · exact hr2
  obtain ⟨hrvc, hbase⟩ := user_fetch hfu
  unfold SailDecodes at hdec
  cases hcr : isRVC (s.read16 s.pc)
  · -- 32-bit instruction
    obtain ⟨-, rfl⟩ := hbase hcr
    simp only [hcr, if_false, Bool.false_eq_true] at hdec hfetch
    have hlen : (BitVec.ofInt 64 4 : BitVec 64) = 4 := by decide
    obtain ⟨σ2, hx, hR2, hF2, hr2, hc2, hs2⟩ :=
      href 4 dom s s' σ1 h1 hF1 he1 hfe1 hm1 hr1 hip1 (by rw [hlen]; exact hstep)
    obtain ⟨σm, hcore, htick⟩ := execCore_of_one hruns hpcv hx
    exact tail _ σm σ2 (run_hart_active_base k _ D he1 hm1 hs1 hfetch (hdec σ1 hE1) ⟨_, hpcv⟩ hcore)
      htick hc2 hs2 hR2 hF2 hr2
  · -- compressed instruction
    obtain ⟨-, rfl⟩ := hrvc hcr
    simp only [hcr, if_true] at hdec hfetch
    have hlen : (BitVec.ofInt 64 2 : BitVec 64) = 2 := by decide
    obtain ⟨σ2, hx, hR2, hF2, hr2, hc2, hs2⟩ :=
      href 2 dom s s' σ1 h1 hF1 he1 hfe1 hm1 hr1 hip1 (by rw [hlen]; exact hstep)
    obtain ⟨σm, hcore, htick⟩ := execCore_of_one hruns hpcv hx
    exact tail _ σm σ2 (run_hart_active_rvc k _ D he1 hm1 hs1 hfetch (hdec σ1 hE1) ⟨_, hpcv⟩ hcore)
      htick hc2 hs2 hR2 hF2 hr2

/-! ## Whole runs -/

theorem run_go_refines_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState}
    (hpre : ∀ s, Reach s₀ s → StepPreFP E dom s σ₀) :
    ∀ (n k j : Nat) (s : State) (σ : SState), Reach s₀ s → InvFP E dom s σ → StepCfgFP σ₀ σ →
      ∃ m σ', (RV64.User.run.go n k s).2.1 = k + m ∧ sailRun m j σ = .ok () σ' ∧
        InvFP E dom (RV64.User.run.go n k s).1 σ' ∧ StepCfgFP σ₀ σ' := by
  intro n
  induction n with
  | zero =>
    intro k j s σ _ hinv hc
    exact ⟨0, σ, rfl, rfl, hinv, hc⟩
  | succ n ih =>
    intro k j s σ hreach hinv hc
    simp only [RV64.User.run.go]
    cases hst : RV64.User.step s with
    | error e => exact ⟨0, σ, rfl, rfl, hinv, hc⟩
    | ok s' =>
      simp only
      obtain ⟨σ1, h1, hinv1, hc1⟩ :=
        step_refines_fp hE j hinv ((hpre s hreach).fpframe hc) hst
      obtain ⟨m, σ2, hm, h2, hinv2, hc2⟩ :=
        ih (k + 1) (j + 1) s' σ1 (hreach.step hst) hinv1 (hc.trans hc1)
      exact ⟨m + 1, σ2, by rw [hm]; omega, sailRun_succ h1 h2, hinv2, hc2⟩

/-- **Run refinement with FP.** The user model's `run n s₀` performs some number `m` of successful
steps; Sail's `try_step`, iterated `m` times from `σ₀`, reaches a state related to the final user
state — integer and FP registers, `fflags`/`frm` (in `fcsr`), `pc` and memory on `dom`. -/
theorem run_refines_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s₀ : State} {σ₀ : SState} (n k : Nat)
    (hinv : InvFP E dom s₀ σ₀) (hpre : ∀ s, Reach s₀ s → StepPreFP E dom s σ₀) :
    ∃ σ, sailRun (RV64.User.run n s₀).2.1 k σ₀ = .ok () σ ∧
      InvFP E dom (RV64.User.run n s₀).1 σ ∧ StepCfgFP σ₀ σ := by
  obtain ⟨m, σ, hm, h, hinv', hc⟩ :=
    run_go_refines_fp hE hpre n 0 k s₀ σ₀ Reach.refl hinv (StepCfgFP.refl _)
  refine ⟨σ, ?_, hinv', hc⟩
  simp only [RV64.User.run, hm, Nat.zero_add]
  exact h

end RV64.User.SailRefine
