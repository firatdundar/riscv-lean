import RISCV.UserSail.System
import RISCV.UserSail.Amo

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

set_option linter.unusedSimpArgs false

/-! ## Step frame -/

/-- `σ'` agrees with `σ` on every register except `x1..x31`, `PC`, `nextPC` and the retired-instruction
counter bookkeeping `minstret`/`minstret_increment` written by Sail's `try_step`. -/
def StepCfg (σ σ' : SState) : Prop :=
  ∀ reg, xnum reg = 0 → reg ≠ PC → reg ≠ nextPC → reg ≠ minstret → reg ≠ minstret_increment →
    σ'.regs.get? reg = σ.regs.get? reg

theorem StepCfg.refl (σ : SState) : StepCfg σ σ := fun _ _ _ _ _ _ => rfl

theorem StepCfg.trans {σ σ1 σ2 : SState} (h1 : StepCfg σ σ1) (h2 : StepCfg σ1 σ2) : StepCfg σ σ2 :=
  fun reg a b c d e => (h2 reg a b c d e).trans (h1 reg a b c d e)

theorem SameCfg.step {σ σ' : SState} (h : SameCfg σ σ') : StepCfg σ σ' :=
  fun reg a b c _ _ => h reg a b c

theorem StepCfg.insert {σ : SState} {reg0 : Register} (v : RegisterType reg0)
    (h : reg0 = minstret ∨ reg0 = minstret_increment) :
    StepCfg σ { σ with regs := σ.regs.insert reg0 v } := by
  intro reg _ _ _ h1 h2
  rw [Std.ExtDHashMap.get?_insert]
  rcases h with rfl | rfl <;> simp [Ne.symm h1, Ne.symm h2]

theorem Env.sframe {σ σ' : SState} (h : Env σ) (hf : StepCfg σ σ') : Env σ' where
  priv := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.priv
  misa := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.misa
  seccfg := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.seccfg

theorem MemEnv.sframe {σ σ' : SState} (h : MemEnv σ) (hf : StepCfg σ σ') : MemEnv σ' where
  mstatus := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.mstatus
  pmm := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pmm
  pmpcfg := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pmpcfg
  pmpaddr := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pmpaddr
  pma := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pma

theorem Access.sframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : Access σ a w perm) (hf : StepCfg σ σ') : Access σ' a w perm where
  width := h.width
  nowrap := h.nowrap
  pma := by unfold PmaOk; rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact hb1, hb2⟩

/-! ## The step environment

Conditions on the Sail state under which `try_step` is just fetch → decode → execute → commit: the
hart is running (not in `WFI`), no interrupt can be taken (`mie = 0`), no landing pad is expected,
and the registers read by the step's bookkeeping exist. None of these registers is written by a
retiring step (they lie outside `StepCfg`'s footprint), so the environment is invariant. -/
structure StepEnv (σ : SState) : Prop where
  h_active : σ.regs.get? hart_state = some (HartState.HART_ACTIVE ())
  h_mie : σ.regs.get? mie = some 0#64
  h_mip : ∃ v, σ.regs.get? mip = some v
  h_mideleg : ∃ v, σ.regs.get? mideleg = some v
  h_meip : ∃ v, σ.regs.get? sig_meip = some v
  h_seip : ∃ v, σ.regs.get? sig_seip = some v
  h_elp : σ.regs.get? elp = some 0#1
  h_mcountinhibit : ∃ v, σ.regs.get? mcountinhibit = some v
  h_minstretcfg : ∃ v, σ.regs.get? minstretcfg = some v
  h_minstret : ∃ v, σ.regs.get? minstret = some v

theorem StepEnv.sframe {σ σ' : SState} (h : StepEnv σ) (hf : StepCfg σ σ')
    (hmi : ∃ v, σ'.regs.get? minstret = some v) : StepEnv σ' where
  h_active := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_active
  h_mie := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_mie
  h_mip := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_mip
  h_mideleg := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_mideleg
  h_meip := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_meip
  h_seip := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_seip
  h_elp := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_elp
  h_mcountinhibit := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_mcountinhibit
  h_minstretcfg := by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.h_minstretcfg
  h_minstret := hmi

theorem currentlyEnabled_S {σ : SState} (he : Env σ) :
    ∃ b, currentlyEnabled extension.Ext_S σ = .ok b σ := by
  obtain ⟨m, hm, _⟩ := he.misa
  rw [currentlyEnabled, currentlyEnabled]
  simp [hartSupports, bind, EStateM.bind, pure, EStateM.pure, readReg_of_get hm]

theorem dispatchInterrupt_none {σ : SState} (he : Env σ) (hm : MemEnv σ) (hs : StepEnv σ) :
    dispatchInterrupt Privilege.Machine σ = .ok none σ := by
  obtain ⟨b, hb⟩ := currentlyEnabled_S he
  obtain ⟨m, hm1, _⟩ := hm.mstatus
  obtain ⟨vip, hip⟩ := hs.h_mip
  obtain ⟨vd, hd⟩ := hs.h_mideleg
  obtain ⟨v1, h1⟩ := hs.h_meip
  obtain ⟨v2, h2⟩ := hs.h_seip
  simp only [dispatchInterrupt, getPendingSet, read_mip, external_interrupts_pending, bind,
    EStateM.bind, hb, pure, EStateM.pure]
  cases b <;>
  simp [bind, EStateM.bind, pure, EStateM.pure, hb, readReg_of_get hip, readReg_of_get hd,
    readReg_of_get h1, readReg_of_get h2, readReg_of_get hs.h_mie, readReg_of_get hm1, zeros]

/-! ## Instruction fetch -/

theorem pmaCheck_fetch {σ : SState} {a : BitVec 64} {w : Nat} (hal : a.toNat % w = 0)
    (hp : PmaAllows σ a w PMA.executable) :
    pmaCheck (.Physaddr a) w (.InstructionFetch ()) .PBMT_PMA false σ =
      .ok (.Ok ⟨.CannotSplit, 0⟩) σ := by
  obtain ⟨regs, r, h1, h2, h3⟩ := hp
  simp [pmaCheck, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    readReg_of_get h1, h2, override_PMA, LeanRV64D.assert, PreSail.assert,
    LeanRV64D.Functions.not, mag_pma_check, is_mag_applicable_access, aligned_paddr hal, h3]

theorem mem_read_fetch {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hw : w = 2 ∨ w = 4) (hal : a.toNat % w = 0) (hwrap : a.toNat + w < 2 ^ 64)
    (hp : PmaAllows σ a w PMA.executable) (hio : NoMMIO σ a w) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), mem_read (.InstructionFetch ()) .PBMT_PMA (.Physaddr a) w false false false σ =
        .ok (.Ok v) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  have hinfo : check_pma_with_pmp_priority (.InstructionFetch ()) .PBMT_PMA .Machine (.Physaddr a) w
      false σ = .ok (.Ok ⟨.CannotSplit, 0⟩) σ := by
    simp [check_pma_with_pmp_priority, bind, EStateM.bind, pmaCheck_fetch hal hp, pure, EStateM.pure]
  obtain ⟨v, hv, hvb⟩ := checked_mem_read_gen hm a w (by omega) hwrap hio f hb _ false false false
    rfl (Or.inl rfl) hinfo
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  refine ⟨v, ?_, hvb⟩
  simp [mem_read, mem_read_priv, mem_read_priv_meta, bind, EStateM.bind, readReg_of_get hm1,
    readReg_of_get he.priv, effectivePrivilege, hm2, hv, MemoryOpResult_drop_meta, pure, EStateM.pure]

/-- A naturally aligned instruction-fetch access of `w ∈ {2, 4}` bytes at `a` to executable, plain,
non-wrapping RAM whose bytes are present in Sail's memory map. -/
structure FetchAccess (σ : SState) (a : BitVec 64) (w : Nat) : Prop where
  width : w = 2 ∨ w = 4
  aligned : a.toNat % w = 0
  nowrap : a.toNat + w < 2 ^ 64
  pma : PmaAllows σ a w PMA.executable
  nommio : NoMMIO σ a w

theorem fetch_bytes_ok {σ : SState} (he : Env σ) (hm : MemEnv σ) (st a : BitVec 64) {w : Nat}
    (hacc : FetchAccess σ a w) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), fetch_bytes st a w σ = .ok (.FetchBytes_Success (v.setWidth (w * 8))) σ ∧
      ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨v, hv, hvb⟩ := mem_read_fetch he hm hacc.width hacc.aligned hacc.nowrap hacc.pma hacc.nommio f hb
  refine ⟨v, ?_, hvb⟩
  simp [fetch_bytes, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    ext_fetch_check_pc, translateAddr_eq he hm a (.InstructionFetch ()) rfl, hv]

theorem ziccif_on (σ : SState) : currentlyEnabled extension.Ext_Ziccif σ = .ok true σ := by
  rw [currentlyEnabled]; simp [hartSupports, pure, EStateM.pure]

theorem access0 {pc : BitVec 64} (h : pc.getLsbD 0 = false) : Sail.BitVec.access pc 0 = 0#1 := by
  have h2 : pc.toNat % 2 = 0 := by
    have := BitVec.getLsbD_eq_getElem (x := pc) (i := 0) (by omega)
    rw [h, BitVec.getElem_eq_testBit_toNat] at this
    simp [Nat.testBit] at this; omega
  simp [Sail.BitVec.access, BitVec.getElem_eq_testBit_toNat, h2]

theorem extract_lo (hi lo : BitVec 16) : Sail.BitVec.extractLsb (hi ++ lo) 15 0 = lo := by
  simp only [Sail.BitVec.extractLsb]; bv_decide

theorem fetch_val {s : State}
    (v : BitVec (8 * 4)) (hv : ∀ b < 8 * 4, v.getLsbD b = (s.mem (s.pc + BitVec.ofNat 64 (b / 8))).getLsbD (b % 8)) :
    v = s.read16 (s.pc + 2) ++ s.read16 s.pc :=
  MemBits.eq (s := s) (a := s.pc) hv (MemBits.read32 s s.pc)

theorem fetch_ok4 {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hal : s.pc.toNat % 4 = 0) (hacc : FetchAccess σ s.pc 4)
    (hb : ∀ j < 4, σ.mem.get? (s.pc.toNat + j) = some (s.mem (s.pc + BitVec.ofNat 64 j))) :
    LeanRV64D.Functions.fetch () σ = .ok (if isRVC (s.read16 s.pc) then .F_RVC (s.read16 s.pc)
      else .F_Base (s.read16 (s.pc + 2) ++ s.read16 s.pc)) σ := by
  have hpc0 : s.pc.getLsbD 0 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]; simp [Nat.testBit]; omega
  obtain ⟨v, hv, hvb⟩ := fetch_bytes_ok he hm s.pc s.pc hacc _ hb
  have hv' := fetch_val v hvb
  subst hv'
  simp [LeanRV64D.Functions.fetch, get_config_rvfi, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    ext_fetch_check_pc, readReg_of_get h.pc, he.zca, ziccif_on, aligned_vaddr hal, access0 hpc0, hv,
    extract_lo, LeanRV64D.Functions.not]
  by_cases hc : isRVC (s.read16 s.pc) = true <;> simp [hc, EStateM.pure]

theorem fetch_val2 {s : State} (a : BitVec 64)
    (v : BitVec (8 * 2)) (hv : ∀ b < 8 * 2, v.getLsbD b = (s.mem (a + BitVec.ofNat 64 (b / 8))).getLsbD (b % 8)) :
    v = s.read16 a :=
  MemBits.eq (s := s) (a := a) hv (MemBits.read16 s a)

theorem not_aligned4 {a : BitVec 64} (h : a.toNat % 4 = 2) : is_aligned_vaddr (.Virtaddr a) 4 = false := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, beq_eq_false_iff_ne, ne_eq]
  rw [← Int.ofNat_tmod]
  omega

theorem addInt_two (a : BitVec 64) : Sail.BitVec.addInt a 2 = a + 2 := by
  simp [Sail.BitVec.addInt]

theorem fetch_ok2 {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hal : s.pc.toNat % 4 = 2) (hacc : FetchAccess σ s.pc 2)
    (hb : ∀ j < 2, σ.mem.get? (s.pc.toNat + j) = some (s.mem (s.pc + BitVec.ofNat 64 j)))
    (hacc2 : isRVC (s.read16 s.pc) = false → FetchAccess σ (s.pc + 2) 2 ∧
      ∀ j < 2, σ.mem.get? ((s.pc + 2).toNat + j) = some (s.mem (s.pc + 2 + BitVec.ofNat 64 j))) :
    LeanRV64D.Functions.fetch () σ = .ok (if isRVC (s.read16 s.pc) then .F_RVC (s.read16 s.pc)
      else .F_Base (s.read16 (s.pc + 2) ++ s.read16 s.pc)) σ := by
  have hpc0 : s.pc.getLsbD 0 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]; simp [Nat.testBit]; omega
  obtain ⟨v, hv, hvb⟩ := fetch_bytes_ok he hm s.pc s.pc hacc _ hb
  have hv' := fetch_val2 s.pc v hvb
  subst hv'
  by_cases hc : isRVC (s.read16 s.pc) = true
  · simp [LeanRV64D.Functions.fetch, get_config_rvfi, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      ext_fetch_check_pc, readReg_of_get h.pc, he.zca, ziccif_on, not_aligned4 hal, access0 hpc0, hv,
      LeanRV64D.Functions.not, hc]
  · obtain ⟨hacc', hb'⟩ := hacc2 (by simpa using hc)
    obtain ⟨u, hu, hub⟩ := fetch_bytes_ok he hm s.pc (s.pc + 2) hacc' _ hb'
    have hu' := fetch_val2 (s.pc + 2) u hub
    subst hu'
    simp only [BitVec.ofNat_eq_ofNat] at hu
    simp [LeanRV64D.Functions.fetch, get_config_rvfi, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      ext_fetch_check_pc, readReg_of_get h.pc, he.zca, ziccif_on, not_aligned4 hal, access0 hpc0, hv,
      LeanRV64D.Functions.not, hc, addInt_two, hu]

/-! ## Sail's step -/

/-- The execute-and-commit core of a step, without the final `tick_pc`. -/
noncomputable def execCore (ins : instruction) (len : Int) : SailM ExecutionResult := do
  LeanRV64D.writeReg nextPC (Sail.BitVec.addInt (← LeanRV64D.readReg PC) len)
  match (← execute ins) with
    | .ExecuteAs other => execute other
    | r => pure r

theorem sailExecute_eq (ins : instruction) (len : Int) :
    sailExecute ins len = (do let r ← execCore ins len; tick_pc (); pure r) := by
  simp only [sailExecute, execCore, bind_assoc]
  congr; funext v; congr; funext u; congr; funext x
  cases x <;> simp

theorem sailExecute_split {ins : instruction} {len : Int} {σ σ2 : SState}
    (h : sailExecute ins len σ = .ok RETIRE_SUCCESS σ2) :
    ∃ σm, execCore ins len σ = .ok RETIRE_SUCCESS σm ∧ tick_pc () σm = .ok () σ2 := by
  rw [sailExecute_eq] at h
  simp only [bind, EStateM.bind] at h
  cases hc : execCore ins len σ with
  | error e t => simp [hc] at h
  | ok r t =>
    rw [hc] at h
    simp only at h
    cases ht : tick_pc () t with
    | error e u => simp [ht] at h
    | ok _ u =>
      rw [ht] at h
      simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, rfl, ht⟩

theorem lpad_off {σ : SState} (hs : StepEnv σ) : is_landing_pad_expected () σ = .ok false σ := by
  simp [is_landing_pad_expected, bind, EStateM.bind, readReg_of_get hs.h_elp, pure, EStateM.pure,
    landing_pad_bits_backwards]

theorem run_hart_active_base {σ σm : SState} (k : Nat) (w : BitVec 32) (ins : instruction)
    (he : Env σ) (hm : MemEnv σ) (hs : StepEnv σ)
    (hf : LeanRV64D.Functions.fetch () σ = .ok (.F_Base w) σ)
    (hd : ext_decode w σ = .ok ins σ)
    (hpc : ∃ v, σ.regs.get? PC = some v)
    {res : ExecutionResult} (hx : execCore ins 4 σ = .ok res σm) :
    run_hart_active k σ = .ok (.Step_Execute (res, zero_extend (m := 32) w)) σm := by
  obtain ⟨v, hv⟩ := hpc
  revert hx
  simp [execCore, readReg_of_get hv, LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind]
  simp [readReg_of_get hv, LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, run_hart_active, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    readReg_of_get he.priv, dispatchInterrupt_none he hm hs, hf, ext_fetch_hook, hd,
    get_config_print_instr, lpad_off hs, LeanRV64D.Functions.not]
  split <;> rename_i heq <;> simp [heq]
  rename_i _ r t
  cases r with
  | ExecuteAs o =>
    simp only
    cases h2 : execute o t <;> simp [EStateM.map, EStateM.pure, throw, throwThe, MonadExceptOf.throw] <;> intro h3 h4 <;> subst h3 h4 <;> simp [h2, EStateM.pure]
  | _ => simp [EStateM.pure] <;> intro h3 h4 <;> subst h3 h4 <;> rfl

theorem run_hart_active_rvc {σ σm : SState} (k : Nat) (h16 : BitVec 16) (ins : instruction)
    (he : Env σ) (hm : MemEnv σ) (hs : StepEnv σ)
    (hf : LeanRV64D.Functions.fetch () σ = .ok (.F_RVC h16) σ)
    (hd : ext_decode_compressed h16 σ = .ok ins σ)
    (hpc : ∃ v, σ.regs.get? PC = some v)
    {res : ExecutionResult} (hx : execCore ins 2 σ = .ok res σm) :
    run_hart_active k σ = .ok (.Step_Execute (res, zero_extend (m := 32) h16)) σm := by
  obtain ⟨v, hv⟩ := hpc
  revert hx
  simp [execCore, readReg_of_get hv, LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind]
  simp [readReg_of_get hv, LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, run_hart_active, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    readReg_of_get he.priv, dispatchInterrupt_none he hm hs, hf, ext_fetch_hook, hd,
    get_config_print_instr, lpad_off hs, LeanRV64D.Functions.not, he.zca]
  split <;> rename_i heq <;> simp [heq]
  rename_i _ r t
  cases r with
  | ExecuteAs o =>
    simp only
    cases h2 : execute o t <;> simp [EStateM.map, EStateM.pure, throw, throwThe, MonadExceptOf.throw] <;> intro h3 h4 <;> subst h3 h4 <;> simp [h2, EStateM.pure]
  | _ => simp [EStateM.pure] <;> intro h3 h4 <;> subst h3 h4 <;> rfl

theorem should_inc_minstret_ok {σ : SState} (hs : StepEnv σ) :
    ∃ b, should_inc_minstret Privilege.Machine σ = .ok b σ := by
  obtain ⟨c1, h1⟩ := hs.h_mcountinhibit
  obtain ⟨c2, h2⟩ := hs.h_minstretcfg
  exact ⟨(_get_Counterin_IR c1 == 0#1 && counter_priv_filter_bit c2 .Machine == 0#1), by simp [should_inc_minstret, bind, EStateM.bind, readReg_of_get h1, readReg_of_get h2, pure, EStateM.pure]⟩

/-- The Sail state after `try_step`'s retire bookkeeping: `minstret` is bumped iff it is enabled. -/
def bumpInstret (b : Bool) (c : BitVec 64) (σ : SState) : SState :=
  if b then { σ with regs := σ.regs.insert minstret (Sail.BitVec.addInt c 1) } else σ

theorem try_step_ok {σ σm σ2 : SState} (k : Nat) (he : Env σ) (hs : StepEnv σ) {b : Bool}
    (hb : should_inc_minstret Privilege.Machine σ = .ok b σ) {ib : BitVec 32}
    (hrun : run_hart_active k { σ with regs := σ.regs.insert minstret_increment b } =
      .ok (.Step_Execute (RETIRE_SUCCESS, ib)) σm)
    (hactm : σm.regs.get? hart_state = some (HartState.HART_ACTIVE ()))
    (htick : tick_pc () σm = .ok () σ2)
    (hinc : σ2.regs.get? minstret_increment = some b) {c : BitVec 64}
    (hmi : σ2.regs.get? minstret = some c) :
    try_step k false σ = .ok false (bumpInstret b c σ2) := by
  have hact1 : ({ σ with regs := σ.regs.insert minstret_increment b } : SState).regs.get? hart_state =
      some (HartState.HART_ACTIVE ()) := by
    rw [Std.ExtDHashMap.get?_insert]; simp; exact hs.h_active
  simp [try_step, bind, EStateM.bind, hb, ext_pre_step_hook, readReg_of_get he.priv,
    LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    readReg_of_get hact1, hrun, LeanRV64D.assert, PreSail.assert, readReg_of_get hactm, htick, hart_is_active,
    readReg_of_get hinc, readReg_of_get hmi, get_config_rvfi, pure, EStateM.pure, RETIRE_SUCCESS]
  cases b <;> simp [bumpInstret, EStateM.bind, readReg_of_get hmi, EStateM.modifyGet, EStateM.pure]

/-! ## Per-instruction refinement contract -/

/-- The per-instruction preconditions of the existing refinement theorems: an even `pc`, even jump and
branch offsets, and the memory-access conditions of loads/stores (`MemOk`) and atomics (`AmoOk`). -/
def InsPre (dom : BitVec 64 → Prop) (s : State) (σ : SState) (i : Instr) : Prop :=
  s.pc.getLsbD 0 = false ∧ EvenOffsets i ∧ MemOk dom s σ i ∧ AmoOk dom s σ i

/-- **Contract.** Started in related states satisfying the environment and `InsPre`, the user step
`exec i` is matched by Sail executing `X` once (no `ExecuteAs` redirection), with memory agreement on
`dom` kept and only `x1..x31`/`PC`/`nextPC` changed. -/
def InsRefines (i : Instr) (X : instruction) : Prop :=
  ∀ (len : Int) (dom : BitVec 64 → Prop) (s s' : State) (σ : SState), R s σ → Env σ → MemEnv σ →
    RMem dom s σ → InsPre dom s σ i → exec i (BitVec.ofInt 64 len) s = .ok s' →
    ∃ σ', sailExecute1 X len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ RMem dom s' σ' ∧ SameCfg σ σ'

/-- The Sail instructions known to refine a user instruction `i` (any `aq`/`rl` bits for atomics, any
`FENCE` fields for fences). -/
def Refinable (i : Instr) (X : instruction) : Prop :=
  toSail i = some X ∨ toSailMem i = some X ∨ (∃ aq rl, toSailAmo aq rl i = some X) ∨
    ((i = .fence ∨ i = .fencei) ∧ NopStep X)

theorem insRefines_of (hres : ResvNop) {i : Instr} {X : instruction} (h : Refinable i X) :
    InsRefines i X := by
  intro len dom s s' σ hR he hm hr hpre hs
  obtain ⟨hpc, hwf, hmo, hao⟩ := hpre
  rcases h with h | h | ⟨aq, rl, h⟩ | ⟨hi, hn⟩
  · obtain ⟨σ', -, h2, -, h4, h5, h6, h7⟩ := exec_refines h hwf len hpc hR he hs
    exact ⟨σ', h7, h2, fun x hx => by rw [h4, h5]; exact hr x hx, h6⟩
  · obtain ⟨σ', -, h2, -, -, h5, h6, h7⟩ := exec_refines_mem h len hR he hm hr hmo hs
    exact ⟨σ', h7, h2, h5, h6⟩
  · obtain ⟨σ', -, h2, -, -, h5, h6, h7⟩ := exec_refines_amo hres aq rl h len hR he hm hr hao hs
    exact ⟨σ', h7, h2, h5, h6⟩
  · obtain ⟨σ', -, h2, -, h4, h5, h6, h7⟩ := exec_refines_nop hi hn len hR he hs
    exact ⟨σ', h7, h2, fun x hx => by rw [h4, h5]; exact hr x hx, h6⟩

/-- Sail runs the decoded instruction `D` as `X`: either `D = X`, or `D` is a compressed instruction
whose `execute` is `ExecuteAs X` (Sail follows exactly one redirection). -/
def Runs (D X : instruction) : Prop := D = X ∨ ExpandsTo D X

theorem execCore_of_one {D X : instruction} (hr : Runs D X) {len : Int} {σ σ2 : SState}
    {v : BitVec 64} (hpc : σ.regs.get? PC = some v)
    (h : sailExecute1 X len σ = .ok RETIRE_SUCCESS σ2) :
    ∃ σm, execCore D len σ = .ok RETIRE_SUCCESS σm ∧ tick_pc () σm = .ok () σ2 := by
  let σ' : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt v len) }
  have hw : (do LeanRV64D.writeReg nextPC (Sail.BitVec.addInt (← LeanRV64D.readReg PC) len) :
      SailM Unit) σ = .ok () σ' := by
    simp [bind, EStateM.bind, readReg_of_get hpc, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, σ']
  have h1 : sailExecute1 X len σ = (do let r ← execute X; tick_pc (); pure r) σ' := by
    simp only [sailExecute1, bind_assoc]
    simp only [bind, EStateM.bind] at hw ⊢
    revert hw
    cases LeanRV64D.readReg PC σ with
    | error e t => simp
    | ok a t =>
      simp only
      cases LeanRV64D.writeReg nextPC (Sail.BitVec.addInt a len) t with
      | error e u => simp
      | ok _ u => intro hw; simp only [EStateM.Result.ok.injEq] at hw; rw [hw.2]
  rw [h1] at h
  simp only [bind, EStateM.bind] at h
  cases hx : execute X σ' with
  | error e t => simp [hx] at h
  | ok r t =>
    rw [hx] at h
    simp only at h
    cases ht : tick_pc () t with
    | error e u => simp [ht] at h
    | ok _ u =>
      rw [ht] at h
      simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨t, ?_, ht⟩
      have hcore : ∀ Y : instruction, execute Y σ' = .ok (.ExecuteAs X) σ' ∨ execute Y σ' = .ok RETIRE_SUCCESS t →
          execCore Y len σ = .ok RETIRE_SUCCESS t := by
        intro Y hY
        simp only [execCore, bind, EStateM.bind] at hw ⊢
        revert hw
        cases LeanRV64D.readReg PC σ with
        | error e t => simp
        | ok a t' =>
          simp only
          cases LeanRV64D.writeReg nextPC (Sail.BitVec.addInt a len) t' with
          | error e u => simp
          | ok _ u =>
            intro hw; simp only [EStateM.Result.ok.injEq] at hw; rw [hw.2]
            simp only
            rcases hY with hY | hY
            · rw [hY]; simp [hx, RETIRE_SUCCESS]
            · rw [hY]; simp [pure, EStateM.pure, RETIRE_SUCCESS]
      rcases hr with rfl | hexp
      · exact hcore D (Or.inr hx)
      · exact hcore D (Or.inl (hexp σ'))

/-! ## Frames for the per-step preconditions -/

theorem AtomRegion.sframe {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : AtomRegion σ a w perm) (hf : StepCfg σ σ') : AtomRegion σ' a w perm where
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact hb1, hb2⟩

theorem FetchAccess.sframe {σ σ' : SState} {a : BitVec 64} {w : Nat}
    (h : FetchAccess σ a w) (hf : StepCfg σ σ') : FetchAccess σ' a w where
  width := h.width
  aligned := h.aligned
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [hf _ rfl (by decide) (by decide) (by decide) (by decide)]; exact hb1, hb2⟩

theorem InsPre.sframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState} {i : Instr}
    (h : InsPre dom s σ i) (hf : StepCfg σ σ') : InsPre dom s σ' i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · cases i <;> simp only [MemOk] at h3 ⊢
    case load => exact ⟨h3.1.sframe hf, h3.2⟩
    case store => exact h3.sframe hf
  · cases i <;> simp only [AmoOk] at h4 ⊢
    case amo => exact ⟨h4.1.sframe hf, h4.2⟩
    case lr => exact ⟨h4.1.sframe hf, h4.2⟩
    case sc => exact ⟨h4.1.sframe hf, h4.2⟩

/-- The instruction-fetch condition: the bytes Sail's `fetch` reads are executable plain RAM covered by
`dom`. Sail reads 4 bytes at a 4-aligned `pc` even for a compressed instruction, otherwise 2 bytes and,
for a 32-bit instruction, 2 more at `pc + 2`. -/
def FetchOk (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Prop :=
  if s.pc.toNat % 4 = 0 then FetchAccess σ s.pc 4 ∧ ∀ j < 4, dom (s.pc + BitVec.ofNat 64 j)
  else FetchAccess σ s.pc 2 ∧ (∀ j < 2, dom (s.pc + BitVec.ofNat 64 j)) ∧
    (isRVC (s.read16 s.pc) = false →
      FetchAccess σ (s.pc + 2) 2 ∧ ∀ j < 2, dom (s.pc + 2 + BitVec.ofNat 64 j))

theorem FetchOk.sframe {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : FetchOk dom s σ) (hf : StepCfg σ σ') : FetchOk dom s σ' := by
  unfold FetchOk at h ⊢
  by_cases hc : s.pc.toNat % 4 = 0
  · simp only [hc, if_true] at h ⊢; exact ⟨h.1.sframe hf, h.2⟩
  · simp only [hc, if_false] at h ⊢
    exact ⟨h.1.sframe hf, h.2.1, fun hr => ⟨(h.2.2 hr).1.sframe hf, (h.2.2 hr).2⟩⟩

theorem fetch_ok {dom : BitVec 64 → Prop} {s : State} {σ : SState} (h : R s σ) (he : Env σ)
    (hm : MemEnv σ) (hr : RMem dom s σ) (hpc : s.pc.getLsbD 0 = false) (hf : FetchOk dom s σ) :
    LeanRV64D.Functions.fetch () σ = .ok (if isRVC (s.read16 s.pc) then .F_RVC (s.read16 s.pc)
      else .F_Base (s.read16 (s.pc + 2) ++ s.read16 s.pc)) σ := by
  unfold FetchOk at hf
  by_cases hc : s.pc.toNat % 4 = 0
  · simp only [hc, if_true] at hf
    exact fetch_ok4 h he hm hc hf.1 (rmem_bytes hr hf.1.nowrap hf.2)
  · simp only [hc, if_false] at hf
    have h2 : s.pc.toNat % 2 = 0 := by
      have := BitVec.getLsbD_eq_getElem (x := s.pc) (i := 0) (by omega)
      rw [hpc, BitVec.getElem_eq_testBit_toNat] at this
      simp [Nat.testBit] at this; omega
    refine fetch_ok2 h he hm (by omega) hf.1 (rmem_bytes hr hf.1.nowrap hf.2.1) (fun hc' => ?_)
    obtain ⟨ha, hd⟩ := hf.2.2 hc'
    exact ⟨ha, rmem_bytes hr ha.nowrap hd⟩

/-! ## One step -/

theorem tick_pc_frame {σ σ' : SState} (h : tick_pc () σ = .ok () σ') :
    (∀ reg, reg ≠ PC → σ'.regs.get? reg = σ.regs.get? reg) ∧ σ'.mem = σ.mem := by
  simp only [tick_pc, bind, EStateM.bind, LeanRV64D.readReg, PreSail.readReg, get, getThe,
    MonadStateOf.get, EStateM.get, LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet] at h
  cases hn : σ.regs.get? nextPC with
  | none => simp [hn, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  | some v =>
    simp [hn, Std.ExtDHashMap.get?_insert_self, pure, EStateM.pure] at h
    subst h
    refine ⟨fun reg hreg => ?_, rfl⟩
    rw [Std.ExtDHashMap.get?_insert]; simp [Ne.symm hreg]

theorem isRVC_false_iff (lo : BitVec 16) : isRVC lo = false ↔ lo.extractLsb' 0 2 = 3#2 := by
  simp only [isRVC, Sail.BitVec.extractLsb, LeanRV64D.Functions.not, Bool.not_eq_false', beq_iff_eq]
  constructor <;> intro h <;> simpa [BitVec.extractLsb] using h

theorem user_fetch {s : State} {i : Instr} {len : BitVec 64} (h : RV64.User.fetch s = some (i, len)) :
    (isRVC (s.read16 s.pc) = true → decode16 (s.read16 s.pc) = some i ∧ len = 2) ∧
    (isRVC (s.read16 s.pc) = false →
      decode32 (s.read16 (s.pc + 2) ++ s.read16 s.pc) = some i ∧ len = 4) := by
  unfold RV64.User.fetch at h
  constructor
  · intro hc
    have : ¬ (s.read16 s.pc).extractLsb' 0 2 = 3#2 := by
      rw [← isRVC_false_iff]; simp [hc]
    simp only [this, if_false, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨a, ha, rfl, rfl⟩ := h
    exact ⟨ha, rfl⟩
  · intro hc
    have : (s.read16 s.pc).extractLsb' 0 2 = 3#2 := (isRVC_false_iff _).1 hc
    simp only [this, if_true, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨a, ha, rfl, rfl⟩ := h
    exact ⟨ha, rfl⟩

/-- Sail decodes the instruction bits at the user `pc` to `D`, in every Sail state satisfying `E`. -/
def SailDecodes (E : SState → Prop) (s : State) (D : instruction) : Prop :=
  if isRVC (s.read16 s.pc) then ∀ σ, E σ → ext_decode_compressed (s.read16 s.pc) σ = .ok D σ
  else ∀ σ, E σ → ext_decode (s.read16 (s.pc + 2) ++ s.read16 s.pc) σ = .ok D σ

/-- The Sail-side invariant of a run: the instruction-independent environments plus an extra
environment `E` (e.g. the decode environment) that is stable under `StepCfg`. -/
structure Inv (E : SState → Prop) (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Prop where
  rel : R s σ
  env : Env σ
  mem : MemEnv σ
  step : StepEnv σ
  rmem : RMem dom s σ
  extra : E σ

/-- What one step needs beyond the invariant: the fetch and per-instruction preconditions, and that
Sail decodes the fetched bits to an instruction `D` that runs as some `X` refining the user's `i`. -/
structure StepPre (E : SState → Prop) (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Prop where
  fetch : FetchOk dom s σ
  ins : ∀ i len, RV64.User.fetch s = some (i, len) →
    InsPre dom s σ i ∧ ∃ D X, SailDecodes E s D ∧ Runs D X ∧ InsRefines i X

theorem StepPre.sframe {E : SState → Prop} {dom : BitVec 64 → Prop} {s : State} {σ σ' : SState}
    (h : StepPre E dom s σ) (hf : StepCfg σ σ') : StepPre E dom s σ' where
  fetch := h.fetch.sframe hf
  ins i len hi := ⟨(h.ins i len hi).1.sframe hf, (h.ins i len hi).2⟩

/-- **Step refinement.** If the user model takes a step `s → s'`, then Sail's `try_step`, started in a
state satisfying the invariant and the step preconditions, retires (returns `false`, not waiting) in a
state related to `s'` that again satisfies the invariant. Only `x1..x31`, `PC`, `nextPC`, `minstret`,
`minstret_increment` and memory change. -/
theorem step_refines {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s s' : State} {σ : SState} (k : Nat)
    (hinv : Inv E dom s σ) (hpre : StepPre E dom s σ) (hstep : RV64.User.step s = .ok s') :
    ∃ σ', try_step k false σ = .ok false σ' ∧ Inv E dom s' σ' ∧ StepCfg σ σ' := by
  obtain ⟨h, he, hm, hs, hr, hEσ⟩ := hinv
  -- the user step
  unfold RV64.User.step at hstep
  cases hfu : RV64.User.fetch s with
  | none => rw [hfu] at hstep; simp [throw, throwThe, MonadExceptOf.throw, Except.instMonad] at hstep
  | some p =>
  obtain ⟨i, len⟩ := p
  rw [hfu] at hstep
  simp only at hstep
  obtain ⟨hip, D, X, hdec, hruns, href⟩ := hpre.ins i len hfu
  have hpc0 := hip.1
  -- the minstret_increment write
  obtain ⟨b, hb⟩ := should_inc_minstret_ok hs
  let σ1 : SState := { σ with regs := σ.regs.insert minstret_increment b }
  have hc1 : StepCfg σ σ1 := StepCfg.insert b (Or.inr rfl)
  have h1 : R s σ1 := h.insert_other (reg := minstret_increment) rfl (by decide) b
  have he1 := he.sframe hc1
  have hm1 := hm.sframe hc1
  obtain ⟨c0, hc0⟩ := hs.h_minstret
  have hmi1 : σ1.regs.get? minstret = some c0 := by
    simp only [σ1]; rw [Std.ExtDHashMap.get?_insert]; simp; exact hc0
  have hs1 := hs.sframe hc1 ⟨c0, hmi1⟩
  have hr1 : RMem dom s σ1 := hr
  have hE1 := hE _ _ hEσ hc1
  have hpre1 := hpre.sframe hc1
  have hip1 := hip.sframe hc1
  have hinc1 : σ1.regs.get? minstret_increment = some b := by
    simp only [σ1]; rw [Std.ExtDHashMap.get?_insert]; simp
  -- fetch
  have hfetch := fetch_ok h1 he1 hm1 hr1 hpc0 hpre1.fetch
  -- execute
  have hpcv := h1.pc
  -- common tail: from `run_hart_active` to `try_step`
  have tail : ∀ (ib : BitVec 32) (lenI : Int) (σm σ2 : SState),
      run_hart_active k σ1 = .ok (.Step_Execute (RETIRE_SUCCESS, ib)) σm →
      tick_pc () σm = .ok () σ2 → SameCfg σ1 σ2 → R s' σ2 → RMem dom s' σ2 →
      ∃ σ', try_step k false σ = .ok false σ' ∧ Inv E dom s' σ' ∧ StepCfg σ σ' := by
    intro ib lenI σm σ2 hrun htick hc2 hR2 hr2
    obtain ⟨htf, htm⟩ := tick_pc_frame htick
    have hact2 : σ2.regs.get? hart_state = some (HartState.HART_ACTIVE ()) := by
      rw [hc2 _ rfl (by decide) (by decide)]; exact hs1.h_active
    have hactm : σm.regs.get? hart_state = some (HartState.HART_ACTIVE ()) := by
      rw [← htf hart_state (by decide)]; exact hact2
    have hinc2 : σ2.regs.get? minstret_increment = some b := by
      rw [hc2 _ rfl (by decide) (by decide)]; exact hinc1
    have hmi2 : σ2.regs.get? minstret = some c0 := by
      rw [hc2 _ rfl (by decide) (by decide)]; exact hmi1
    refine ⟨bumpInstret b c0 σ2, try_step_ok k he hs hb hrun hactm htick hinc2 hmi2, ?_, ?_⟩
    · have hc3 : StepCfg σ2 (bumpInstret b c0 σ2) := by
        unfold bumpInstret; split
        · exact StepCfg.insert _ (Or.inl rfl)
        · exact StepCfg.refl _
      have hcf : StepCfg σ (bumpInstret b c0 σ2) := (hc1.trans hc2.step).trans hc3
      refine ⟨?_, he.sframe hcf, hm.sframe hcf, hs.sframe hcf ?_, ?_, hE _ _ hEσ hcf⟩
      · unfold bumpInstret; split
        · exact hR2.insert_other rfl (by decide) _
        · exact hR2
      · unfold bumpInstret; split
        · exact ⟨Sail.BitVec.addInt c0 1, by rw [Std.ExtDHashMap.get?_insert]; simp⟩
        · exact ⟨c0, hmi2⟩
      · unfold bumpInstret; split
        · exact hr2
        · exact hr2
    · have hc3 : StepCfg σ2 (bumpInstret b c0 σ2) := by
        unfold bumpInstret; split
        · exact StepCfg.insert _ (Or.inl rfl)
        · exact StepCfg.refl _
      exact (hc1.trans hc2.step).trans hc3
  obtain ⟨hrvc, hbase⟩ := user_fetch hfu
  unfold SailDecodes at hdec
  cases hcr : isRVC (s.read16 s.pc)
  · -- 32-bit instruction
    obtain ⟨-, rfl⟩ := hbase hcr
    simp only [hcr, if_false, Bool.false_eq_true] at hdec hfetch
    have hlen : (BitVec.ofInt 64 4 : BitVec 64) = 4 := by decide
    obtain ⟨σ2, hx, hR2, hr2, hc2⟩ := href 4 dom s s' σ1 h1 he1 hm1 hr1 hip1 (by rw [hlen]; exact hstep)
    obtain ⟨σm, hcore, htick⟩ := execCore_of_one hruns hpcv hx
    exact tail _ 4 σm σ2 (run_hart_active_base k _ D he1 hm1 hs1 hfetch (hdec σ1 hE1) ⟨_, hpcv⟩ hcore)
      htick hc2 hR2 hr2
  · -- compressed instruction
    obtain ⟨-, rfl⟩ := hrvc hcr
    simp only [hcr, if_true] at hdec hfetch
    have hlen : (BitVec.ofInt 64 2 : BitVec 64) = 2 := by decide
    obtain ⟨σ2, hx, hR2, hr2, hc2⟩ := href 2 dom s s' σ1 h1 he1 hm1 hr1 hip1 (by rw [hlen]; exact hstep)
    obtain ⟨σm, hcore, htick⟩ := execCore_of_one hruns hpcv hx
    exact tail _ 2 σm σ2 (run_hart_active_rvc k _ D he1 hm1 hs1 hfetch (hdec σ1 hE1) ⟨_, hpcv⟩ hcore)
      htick hc2 hR2 hr2

end RV64.User.SailRefine
