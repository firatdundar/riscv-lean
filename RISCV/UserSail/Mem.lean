import RISCV.UserSail.Core

/-!
# Refinement of user-model loads and stores by Sail

Extends `RISCV.UserSail.Core` (`exec_refines`) to the integer loads and stores (`lb`..`ld`,
`lbu`..`lwu`, `sb`..`sd`), aligned and misaligned, through Sail's whole memory path:
`vmem_read`/`vmem_write` → `translateAddr` (Bare in M-mode) → `mem_read`/`mem_write_ea`/`mem_write_value`
→ `checked_mem_read`/`checked_mem_write` (PMA check, `split_misaligned` loop, the 16-entry `pmpCheck`
loop, MMIO test, `read_ram`/`write_ram`).

Main result: `exec_refines_mem`. Hypotheses beyond `R`/`Env` and why they are needed (each is a real
difference between the two models, not a proof artefact):
* `MemEnv`: `mstatus.MPRV = 0` (no privilege override), `mseccfg.PMM = 0` (no pointer masking: with
  it Sail masks the high address bits), PMP entries all OFF (so M-mode PMP check passes).
* `Access`: width ∈ {1,2,4,8}; `a.toNat + w < 2^64` (the user model wraps addresses mod 2^64, Sail's
  memory is indexed by `Nat` and does not); the PMA region grants the permission and raises no
  misaligned exception; the access does not touch CLINT / test-signature / HTIF `tohost` (MMIO).
* `RMem dom`: Sail's byte map holds, at `x.toNat`, the user byte `s.mem x` for `x ∈ dom`; a load
  needs its bytes in `dom` (Sail throws on an absent byte, the user memory is total).
Misaligned accesses are allowed by the platform configuration (no exception) and Sail splits them
into naturally aligned pieces; we prove the pieces assemble to the same bytes.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace RV64.User.SailRefine

/-! ## Generic helpers -/
theorem getLsbD_cast_eq {w w' : Nat} (h : w = w') (x : BitVec w) (i : Nat) :
    (h ▸ x).getLsbD i = x.getLsbD i := by subst h; rfl

theorem readByte_ok {σ : SState} {a : Nat} {v : BitVec 8} (h : σ.mem.get? a = some v) :
    (PreSail.readByte a : SailM _) σ = .ok v σ := by
  have h' : σ.mem[a]? = some v := by simpa using h
  simp [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h', pure, EStateM.pure]

theorem readBytes_ok (σ : SState) : ∀ (n a : Nat) (f : Nat → BitVec 8),
    (∀ j < n, σ.mem.get? (a + j) = some (f j)) →
    ∃ v : BitVec (8 * n), (PreSail.readBytes n a : SailM _) σ = .ok (v, none) σ ∧
      ∀ b < 8 * n, v.getLsbD b = (f (b / 8)).getLsbD (b % 8)
  | 0, a, f, _ => ⟨_, rfl, fun b hb => by omega⟩
  | 1, a, f, h => by
    refine ⟨?val, ?eq, ?bits⟩
    case eq =>
      simp only [PreSail.readBytes, bind, EStateM.bind, readByte_ok (by simpa using h 0 (by omega)), pure,
        EStateM.pure]
      rfl
    case bits =>
      intro b hb
      have : b / 8 = 0 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  | m + 2, a, f, h => by
    obtain ⟨v, hv, hb⟩ := readBytes_ok σ (m + 1) (a + 1) (fun j => f (j + 1))
      (fun j hj => by rw [show a + 1 + j = a + (j + 1) by omega]; exact h _ (by omega))
    refine ⟨?val2, ?eq2, ?bits2⟩
    case eq2 =>
      simp only [PreSail.readBytes, bind, EStateM.bind, readByte_ok (by simpa using h 0 (by omega)), hv,
        pure, EStateM.pure]
      rfl
    case bits2 =>
      intro b hb'
      change (v ++ f 0).getLsbD b = _
      simp only [BitVec.getLsbD_append]
      by_cases hb8 : b < 8
      · simp [hb8, Nat.div_eq_of_lt hb8, Nat.mod_eq_of_lt hb8]
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 8 := ⟨b - 8, by omega⟩
        simp only [show ¬ (c + 8 < 8) by omega, decide_false, cond_false, Nat.add_sub_cancel]
        rw [hb c (by omega), Nat.add_div_right _ (by omega), Nat.add_mod_right]
        simp


structure MemEnv (σ : SState) : Prop where
  mstatus : ∃ m, σ.regs.get? mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  pmm : ∃ c, σ.regs.get? mseccfg = some c ∧ _get_Seccfg_PMM c = 0#2
  pmpcfg : ∃ cfg, σ.regs.get? pmpcfg_n = some cfg ∧ ∀ i : Nat, _get_Pmpcfg_ent_A cfg[i]! = 0#2
  pmpaddr : ∃ ad, σ.regs.get? pmpaddr_n = some ad
  /-- The PMA region table exists (read by every PMA check, e.g. by the prefetch hints). -/
  pma : ∃ regs, σ.regs.get? pma_regions = some regs

theorem effPriv_eq {σ : SState} (he : Env σ) (hm : MemEnv σ) (acc : MemoryAccessType mem_payload) :
    (do effectivePrivilege acc (← LeanRV64D.readReg mstatus) (← LeanRV64D.readReg cur_privilege) : SailM _) σ
      = .ok Privilege.Machine σ := by
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  simp [effectivePrivilege, bind, EStateM.bind, readReg_of_get hm1, readReg_of_get he.priv, hm2, pure, EStateM.pure]

theorem loop_const {ε ε' S β : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → ExceptT ε (EStateM ε' S) (ForInStep β)) (σ : S) (b : β)
    (hf : ∀ i h, (f i h b).run σ = .ok (.ok (.yield b)) σ) (i : Int) hs :
    (IntRange.forIn'.loop range f b i hs).run σ = .ok (.ok b) σ := by
  suffices H : ∀ b', b' = b → (IntRange.forIn'.loop range f b' i hs).run σ = .ok (.ok b) σ from H b rfl
  intro b'
  induction b', i, hs using IntRange.forIn'.loop.induct range with
  | case1 b' i hs hmem ih =>
    intro hb; subst hb
    rw [IntRange.forIn'.loop]
    have h1 := hf i hmem
    simp only [hmem, ↓reduceDIte]
    simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, EStateM.bind] at h1 ih ⊢
    rw [h1]
    exact ih _ rfl
  | case2 b' i hs hmem =>
    intro hb; subst hb
    rw [IntRange.forIn'.loop]
    simp [hmem]
    rfl

theorem loop_const_bind {ε ε' S β γ : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → ExceptT ε (EStateM ε' S) (ForInStep β)) (σ : S) (b : β)
    (hf : ∀ i h, (f i h b).run σ = .ok (.ok (.yield b)) σ) (i : Int) hs
    (k : β → ExceptT ε (EStateM ε' S) γ) :
    (ExceptT.bind (IntRange.forIn'.loop range f b i hs) k).run σ = (k b).run σ := by
  have := loop_const range f σ b hf i hs
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, EStateM.bind, ExceptT.bindCont] at this ⊢
  rw [this]

theorem pmpReadAddrReg_ok {σ : SState} (hm : MemEnv σ) (n : Nat) :
    ∃ v, pmpReadAddrReg n σ = .ok v σ := by
  obtain ⟨cfg, hc1, hc2⟩ := hm.pmpcfg
  obtain ⟨ad, ha1⟩ := hm.pmpaddr
  simp only [pmpReadAddrReg, bind, EStateM.bind, readReg_of_get hc1, readReg_of_get ha1, pure, EStateM.pure]
  rw [hc2 n]
  split <;> exact ⟨_, rfl⟩

theorem pmpCheck_eq {σ : SState} (hm : MemEnv σ) (p : physaddr) (w : Nat)
    (acc : MemoryAccessType mem_payload) : pmpCheck p w acc Privilege.Machine σ = .ok none σ := by
  obtain ⟨cfg, hc1, hc2⟩ := hm.pmpcfg
  obtain ⟨ad, ha1⟩ := hm.pmpaddr
  simp only [pmpCheck, LeanRV64D.SailME.run, PreSail.PreSailME.run, forIn, forIn', IntRange.forIn',
    sys_pmp_count]
  simp only [Int.reduceSub, beq_iff_eq]
  rw [if_neg (by decide)]
  simp only [bind, EStateM.bind]
  rw [loop_const_bind]
  · rw [if_pos (by decide)]
    simp [pure, EStateM.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]
  · intro i hi
    have hA : ∀ (c : BitVec 8) a b, _get_Pmpcfg_ent_A c = 0#2 →
        pmpMatchAddr p (to_bits w) c a b = pure pmpAddrMatch.PMP_NoMatch := by
      intro c a b h; simp [pmpMatchAddr, h, pmpAddrMatchType_encdec_backwards]
    have hI : ∀ j : Int, _get_Pmpcfg_ent_A cfg[j]! = 0#2 := by
      intro j
      have : (cfg[j]! : BitVec 8) = cfg[j.toNat]! := by
        simp [getElem!_def, getElem?_def]; rfl
      rw [this]; exact hc2 _
    obtain ⟨v1, hv1⟩ := pmpReadAddrReg_ok hm (i.toNat - 1)
    obtain ⟨v2, hv2⟩ := pmpReadAddrReg_ok hm i.toNat
    split <;>
    · simp [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, EStateM.bind, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, readReg_of_get hc1, hv1, hv2, Functor.map, EStateM.map, hA _ _ _ (hI _), pure, EStateM.pure, ExceptT.pure]

@[simp] theorem beq_machine : (Privilege.Machine == Privilege.Machine) = true := by decide
@[simp] theorem beq_bare : (SATPMode.Bare == SATPMode.Bare) = true := by decide
@[simp] theorem beq_01 : ((0#1 : BitVec 1) == 1#1) = false := by decide
@[simp] theorem bne_bare : (SATPMode.Bare != SATPMode.Bare) = false := by decide

theorem zext_extract_id (a : BitVec 64) :
    Sail.BitVec.zeroExtend (BitVec.extractLsb 63 0 a) 64 = a := by
  simp [Sail.BitVec.zeroExtend]; bv_decide

theorem get_pmlen_eq {σ : SState} (hm : MemEnv σ) (acc : MemoryAccessType mem_payload) :
    get_pmlen acc Privilege.Machine σ = .ok 0 σ := by
  obtain ⟨m, hm1, _⟩ := hm.mstatus
  obtain ⟨c, hc1, hc2⟩ := hm.pmm
  simp only [get_pmlen, is_pmm_applicable, get_pmm, bind, EStateM.bind, readReg_of_get hm1,
    readReg_of_get hc1, hc2, pure, EStateM.pure]
  split <;> simp [EStateM.bind, readReg_of_get hc1, hc2, EStateM.pure, pmm_mode_backwards]

theorem transform_effective_address_eq {σ : SState} (he : Env σ) (hm : MemEnv σ)
    (acc : MemoryAccessType mem_payload) (a : BitVec 64) :
    transform_effective_address (.Virtaddr a) acc σ = .ok (.Virtaddr a) σ := by
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  simp [transform_effective_address, bind, EStateM.bind, readReg_of_get hm1, readReg_of_get he.priv,
    effectivePrivilege, hm2, pure, EStateM.pure, get_pmlen_eq hm, translationMode, pm_transform_PA,
    zero_extend, Sail.BitVec.extractLsb, LeanRV64D.Functions.xlen, zext_extract_id]
  done

theorem get_transformed_data_addr_eq {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (rs1 : Reg) (off : BitVec 64) (acc : MemoryAccessType mem_payload) (w : Nat) :
    get_transformed_data_addr (rr rs1) off acc w σ =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.getX rs1 + off))) σ := by
  simp [get_transformed_data_addr, ext_data_get_addr, bind, EStateM.bind, h.rX, pure, EStateM.pure,
    transform_effective_address_eq he hm]

theorem translateAddr_eq {σ : SState} (he : Env σ) (hm : MemEnv σ) (a : BitVec 64)
    (acc : MemoryAccessType mem_payload) (hacc : is_shadow_stack_access acc σ = .ok false σ) :
    translateAddr (.Virtaddr a) acc σ = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) σ := by
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  simp [translateAddr, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, translationMode, hacc,
    bits_of_virtaddr, zero_extend, init_ext_ptw, Sail.BitVec.zeroExtend]
  done

/-- The PMA region covering `[a, a+w)` grants `perm` and raises no misaligned-access exception. -/
def PmaOk (σ : SState) (a : BitVec 64) (w : Nat) (perm : PMA → Bool) : Prop :=
  ∃ regs r, σ.regs.get? pma_regions = some regs ∧ matching_pma_region regs (.Physaddr a) w = some r ∧
    perm r.attributes = true ∧ r.attributes.misaligned_exceptions.load_store = none

theorem mag_pma_check_ok {σ : SState} (attrs : PMA) (h4 : attrs.misaligned_exceptions.load_store = none)
    (acc : MemoryAccessType mem_payload) (hacc : acc = .Load .Data ∨ acc = .Store .Data)
    (p : physaddr) (w : Nat) : ∃ x, mag_pma_check attrs acc p w σ = .ok (.Ok x) σ := by
  rcases hacc with rfl | rfl <;>
  · simp only [mag_pma_check, is_mag_applicable_access, pma_misaligned_exception, h4, bind,
      EStateM.bind, pure, EStateM.pure]
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

theorem pmaCheck_ok {σ : SState} {a : BitVec 64} {w : Nat} {acc : MemoryAccessType mem_payload}
    {perm : PMA → Bool} (hacc : acc = .Load .Data ∧ perm = PMA.readable ∨ acc = .Store .Data ∧ perm = PMA.writable)
    (hp : PmaOk σ a w perm) :
    ∃ info, pmaCheck (.Physaddr a) w acc .PBMT_PMA false σ = .ok (.Ok info) σ := by
  obtain ⟨regs, r, h1, h2, h3, h4⟩ := hp
  obtain ⟨x, hx⟩ := mag_pma_check_ok (σ := σ) r.attributes h4 acc
    (by rcases hacc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp) (.Physaddr a) w
  rcases hacc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp [pmaCheck, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      readReg_of_get h1, h2, h3, override_PMA, LeanRV64D.assert, PreSail.assert,
      LeanRV64D.Functions.not, hx]

theorem split_access_ok {σ : SState} (addr : BitVec 64) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    ∃ N sw : Nat, split_access addr w σ = .ok ((N : Int), (sw : Int)) σ ∧ N * sw = w ∧ 0 < sw := by
  simp only [split_access]
  generalize Sail.BitVec.countTrailingZeros addr = aa
  generalize hcz : Sail.BitVec.countTrailingZeros (to_bits (l := _) w) = c
  have hwc : w = 2 ^ c ∧ c ≤ 3 := by
    rcases hw with rfl | rfl | rfl | rfl <;>
    · subst hcz; exact ⟨by decide, by decide⟩
  obtain ⟨rfl, hc3⟩ := hwc
  obtain ⟨k, hk, hkc⟩ : ∃ k : Nat, @Min.min Int _ (Nat.cast aa) (Nat.cast c) = (Nat.cast k : Int) ∧ k ≤ c :=
    ⟨Nat.min aa c, by simp [Nat.min_def, Int.min_def]; split <;> rfl, Nat.min_le_right aa c⟩
  rw [hk]
  have hp : ((fun x y => x ^ y) (2 : Int) (k : Int) : Int) = ((2 ^ k : Nat) : Int) := by
    change (2 : Int) ^ (k : Int).toNat = _; simp
  have hd : (2:Nat) ^ k ∣ 2 ^ c := Nat.pow_dvd_pow 2 hkc
  have e2 : (2 ^ c / 2 ^ k) * 2 ^ k = 2 ^ c := Nat.div_mul_cancel hd
  have e1 : ((2 ^ c : Nat) : Int).tdiv ((2 ^ k : Nat) : Int) = ((2 ^ c / 2 ^ k : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; simp
  refine ⟨2 ^ c / 2 ^ k, 2 ^ k, ?_, e2, Nat.two_pow_pos k⟩
  simp only [hp, e1]
  have e3 : (((2 ^ c / 2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int)).toNat = 2 ^ c := by
    rw [← Int.natCast_mul, e2, Int.toNat_natCast]
  simp only [e3]
  simp [LeanRV64D.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, e3]

theorem split_misaligned_ok {σ : SState} (p : physaddr) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8)
    (g : Nat) (sp : Splittability) :
    ∃ N sw : Nat, split_misaligned p w g sp σ = .ok ((N : Int), (sw : Int)) σ ∧ N * sw = w ∧ 0 < sw := by
  obtain ⟨addr⟩ := p
  simp only [split_misaligned]
  split
  · exact ⟨1, w, rfl, by omega, by omega⟩
  · simp only [sys_misaligned_byte_by_byte, Bool.false_eq_true, ↓reduceIte]
    exact split_access_ok addr w hw

theorem check_pma_ok {σ : SState} {a : BitVec 64} {w : Nat}
    {acc : MemoryAccessType mem_payload} {perm : PMA → Bool}
    (hacc : acc = .Load .Data ∧ perm = PMA.readable ∨ acc = .Store .Data ∧ perm = PMA.writable)
    (hp : PmaOk σ a w perm) :
    ∃ info, check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w false σ = .ok (.Ok info) σ := by
  obtain ⟨info, hi⟩ := pmaCheck_ok hacc hp
  exact ⟨info, by simp [check_pma_with_pmp_priority, bind, EStateM.bind, hi, pure, EStateM.pure]⟩

theorem go_inv {ε ε' S α : Type} (cond : α → ExceptT ε (EStateM ε' S) Bool)
    (f : α → ExceptT ε (EStateM ε' S) α) (P : Nat → α → S → Prop) (Q : α → S → Prop) (K : Nat)
    (hf : ∀ k x σ, P k x σ → ∃ x' σ', (f x).run σ = .ok (.ok x') σ' ∧
      ((cond x').run σ' = .ok (.ok true) σ' ∧ Q x' σ' ∨
        (cond x').run σ' = .ok (.ok false) σ' ∧ P (k + 1) x' σ'))
    (hK : ∀ k x σ, P k x σ → k < K) :
    ∀ n k x σ, P k x σ → K ≤ k + n →
      ∃ y σ', (untilFuelM.go cond f x n).run σ = .ok (.ok y) σ' ∧ Q y σ' := by
  intro n
  induction n with
  | zero => intro k x σ hP hle; have := hK k x σ hP; omega
  | succ n ih =>
    intro k x σ hP hle
    obtain ⟨x', σ', h1, h2⟩ := hf k x σ hP
    rw [untilFuelM.go]
    rcases h2 with ⟨h2, hQ⟩ | ⟨h2, hP'⟩
    · refine ⟨x', σ', ?_, hQ⟩
      simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, EStateM.bind] at h1 h2 ⊢
      rw [h1]; simp only [EStateM.bind, h2, ExceptT.bindCont]; rfl
    · obtain ⟨y, σ'', h3, hQ⟩ := ih (k + 1) x' σ' hP' (by omega)
      refine ⟨y, σ'', ?_, hQ⟩
      simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, EStateM.bind] at h1 h2 h3 ⊢
      rw [h1]; simp only [EStateM.bind, h2, ExceptT.bindCont]; simpa using h3

/-- `[a, a+w)` does not overlap any MMIO device of the Sail platform (CLINT, the test-signature
region, the HTIF `tohost` word). -/
def NoMMIO (σ : SState) (a : BitVec 64) (w : Nat) : Prop :=
  (a.toNat + w ≤ (@BitVec.toNat 64 plat_clint_base) ∨ (@BitVec.toNat 64 plat_clint_base) + (@BitVec.toNat 64 plat_clint_size) ≤ a.toNat) ∧
  (a.toNat + w ≤ (@BitVec.toNat 64 plat_sig_base) ∨ (@BitVec.toNat 64 plat_sig_base) + (@BitVec.toNat 64 plat_sig_size) ≤ a.toNat) ∧
  ∃ hb, σ.regs.get? htif_tohost_base = some hb ∧
    ∀ b, hb = some b → a.toNat + w ≤ b.toNat ∨ b.toNat + htif_tohost_size ≤ a.toNat

theorem NoMMIO.sub {σ : SState} {a q : BitVec 64} {w sw : Nat} (h : NoMMIO σ a w)
    (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat + sw ≤ a.toNat + w) : NoMMIO σ q sw := by
  obtain ⟨c, s, hb, hb1, hb2⟩ := h
  refine ⟨by omega, by omega, hb, hb1, fun b hb' => ?_⟩
  have := hb2 b hb'; omega

theorem htif_cond (q b : BitVec 64) (sw : Nat) (hq : q.toNat + sw < 2 ^ 64)
    (h : q.toNat + sw ≤ b.toNat ∨ b.toNat + 8 ≤ q.toNat) :
    (decide ((Int.ofNat q.toNat) < Int.ofNat (b + BitVec.ofInt 64 8).toNat) &&
      decide (Int.ofNat (q + BitVec.ofInt 64 (sw : Int)).toNat > Int.ofNat b.toNat)) = false := by
  have h1 : (q + BitVec.ofInt 64 (sw : Int)).toNat = q.toNat + sw := by
    simp [BitVec.toNat_add]; omega
  rcases h with h | h
  · simp [h1]; omega
  · have h2 : (b + BitVec.ofInt 64 8).toNat = b.toNat + 8 := by simp [BitVec.toNat_add]; omega
    simp [h2]; omega

theorem within_htif_false {σ : SState} {q : BitVec 64} {sw : Nat} (h : NoMMIO σ q sw)
    (hq : q.toNat + sw < 2 ^ 64) : within_htif_writable (.Physaddr q) sw σ = .ok false σ := by
  obtain ⟨_, _, hb, hb1, hb2⟩ := h
  simp only [within_htif_writable, bind, EStateM.bind, readReg_of_get hb1]
  cases hb with
  | none => rfl
  | some b =>
    have := hb2 b rfl
    simp only [pure, EStateM.pure, zopz0zI_u, zopz0zK_u, Sail.BitVec.toNatInt, Sail.BitVec.addInt,
      htif_tohost_size] at this ⊢
    show EStateM.Result.ok _ σ = _
    congr 1
    exact htif_cond q b sw hq this

theorem range_false (B S q sw : Nat) (hsw : 0 < sw) (h : q + sw ≤ B ∨ B + S ≤ q) :
    (decide (Int.ofNat B ≤ Int.ofNat q) &&
      decide (Int.ofNat q + (sw : Int) ≤ Int.ofNat B + Int.ofNat S)) = false := by
  simp; omega

theorem within_mmio_readable_false {σ : SState} {q : BitVec 64} {sw : Nat} (h : NoMMIO σ q sw)
    (hq : q.toNat + sw < 2 ^ 64) (hsw : 0 < sw) : within_mmio_readable (.Physaddr q) sw σ = .ok false σ := by
  have hh := within_htif_false h hq
  obtain ⟨hc, hs, _⟩ := h
  simp only [within_mmio_readable, within_htif_readable, get_config_rvfi, Bool.false_eq_true,
    ↓reduceIte, bind, EStateM.bind, within_clint, within_sig, plat_have_clint, plat_have_sig,
    LeanRV64D.Functions.not, pure, EStateM.pure, Sail.BitVec.toNatInt, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, range_false _ _ _ _ hsw hc, range_false _ _ _ _ hsw hs, hh]
  simp
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  all_goals omega

theorem within_mmio_writable_false {σ : SState} {q : BitVec 64} {sw : Nat} (h : NoMMIO σ q sw)
    (hq : q.toNat + sw < 2 ^ 64) (hsw : 0 < sw) : within_mmio_writable (.Physaddr q) sw σ = .ok false σ := by
  have hh := within_htif_false h hq
  obtain ⟨hc, hs, _⟩ := h
  simp only [within_mmio_writable, get_config_rvfi, Bool.false_eq_true,
    ↓reduceIte, bind, EStateM.bind, within_clint, within_sig, plat_have_clint, plat_have_sig,
    LeanRV64D.Functions.not, pure, EStateM.pure, Sail.BitVec.toNatInt, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, range_false _ _ _ _ hsw hc, range_false _ _ _ _ hsw hs, hh]
  simp
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> omega



/-- Read kinds that `read_ram` accepts (plain and the load-reserved kinds). -/
def GoodRK (rk : read_kind) : Prop :=
  rk = .Read_plain ∨ rk = .Read_RISCV_reserved ∨ rk = .Read_RISCV_reserved_acquire ∨
    rk = .Read_RISCV_reserved_strong_acquire

theorem read_ram_gen {σ : SState} {rk : read_kind} (hrk : GoodRK rk) (q : BitVec 64) (n : Nat)
    (f : Nat → BitVec 8) (h : ∀ j < n, σ.mem.get? (q.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * n), read_ram rk (.Physaddr q) n false σ = .ok (v, ()) σ ∧
      ∀ b < 8 * n, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨v, hv, hb⟩ := readBytes_ok σ n q.toNat f h
  refine ⟨v, ?_, hb⟩
  rcases hrk with rfl | rfl | rfl | rfl <;>
  simp [read_ram, bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read,
    PreSail.sail_mem_read, hv, default_meta]

theorem read_ram_ok {σ : SState} (q : BitVec 64) (n : Nat) (f : Nat → BitVec 8)
    (h : ∀ j < n, σ.mem.get? (q.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * n), read_ram .Read_plain (.Physaddr q) n false σ = .ok (v, ()) σ ∧
      ∀ b < 8 * n, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) :=
  read_ram_gen (Or.inl rfl) q n f h

theorem writeByte_ok (σ : SState) (a : Nat) (b : BitVec 8) :
    (PreSail.writeByte a b : SailM _) σ = .ok () { σ with mem := σ.mem.insert a b } := by
  simp [PreSail.writeByte, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]

theorem forM_writeByte_ok : ∀ (n : Nat) (σ : SState) (a : Nat) (g : Nat → BitVec 8),
    ∃ M, (List.forM (List.ofFn (fun i : Fin n => (a + i.val, g i.val)))
        (fun p => PreSail.writeByte p.1 p.2) : SailM _) σ = .ok () { σ with mem := M } ∧
      ∀ k, M.get? k = if a ≤ k ∧ k < a + n then some (g (k - a)) else σ.mem.get? k
  | 0, σ, a, g => ⟨σ.mem, rfl, fun k => by simp; omega⟩
  | n + 1, σ, a, g => by
    obtain ⟨M, hM, hk⟩ := forM_writeByte_ok n { σ with mem := σ.mem.insert a (g 0) } (a + 1)
      (fun j => g (j + 1))
    refine ⟨M, ?_, ?_⟩
    · rw [List.ofFn_succ]
      simp only [List.forM]
      simp only [bind, EStateM.bind, Fin.val_zero, Nat.add_zero, writeByte_ok, Fin.val_succ]
      have e : (fun i : Fin n => (a + (i.val + 1), g (i.val + 1))) =
          (fun i : Fin n => (a + 1 + i.val, g (i.val + 1))) := by
        funext i; congr 1; omega
      simp only [e]
      exact hM
    · intro k
      rw [hk k]
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      by_cases h1 : k = a
      · subst h1; simp; intro h; omega
      · by_cases h2 : a + 1 ≤ k ∧ k < a + 1 + n
        · rw [if_pos h2, if_pos (show a ≤ k ∧ k < a + (n + 1) by omega)]
          congr 2; omega
        · rw [if_neg h2, if_neg (show ¬(a ≤ k ∧ k < a + (n + 1)) by omega)]
          simp [Ne.symm h1]

theorem writeBytes_ok (σ : SState) (a n : Nat) (v : BitVec (8 * n)) :
    ∃ M, (PreSail.writeBytes a v : SailM _) σ = .ok true { σ with mem := M } ∧
      ∀ k, M.get? k = if a ≤ k ∧ k < a + n then some (v.extractLsb' (8 * (k - a)) 8)
        else σ.mem.get? k := by
  obtain ⟨M, hM, hk⟩ := forM_writeByte_ok n σ a (fun j => v.extractLsb' (8 * j) 8)
  refine ⟨M, ?_, hk⟩
  simp only [PreSail.writeBytes, bind, EStateM.bind]
  rw [hM]; rfl


/-- Write kinds that `write_ram` accepts (plain and the store-conditional kinds). -/
def GoodWK (wk : write_kind) : Prop :=
  wk = .Write_plain ∨ wk = .Write_RISCV_conditional ∨ wk = .Write_RISCV_conditional_release ∨
    wk = .Write_RISCV_conditional_strong_release

theorem write_ram_gen {wk : write_kind} (hwk : GoodWK wk) (σ : SState) (q : BitVec 64) (n : Nat)
    (v : BitVec (8 * n)) :
    ∃ M, write_ram wk (.Physaddr q) n v () σ = .ok true { σ with mem := M } ∧
      ∀ k, M.get? k = if q.toNat ≤ k ∧ k < q.toNat + n then some (v.extractLsb' (8 * (k - q.toNat)) 8)
        else σ.mem.get? k := by
  obtain ⟨M, hM, hk⟩ := writeBytes_ok σ q.toNat n v
  refine ⟨M, ?_, hk⟩
  rcases hwk with rfl | rfl | rfl | rfl <;>
  simp [write_ram, bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write,
    PreSail.sail_mem_write, hM]

theorem write_ram_ok (σ : SState) (q : BitVec 64) (n : Nat) (v : BitVec (8 * n)) :
    ∃ M, write_ram .Write_plain (.Physaddr q) n v () σ = .ok true { σ with mem := M } ∧
      ∀ k, M.get? k = if q.toNat ≤ k ∧ k < q.toNat + n then some (v.extractLsb' (8 * (k - q.toNat)) 8)
        else σ.mem.get? k :=
  write_ram_gen (Or.inl rfl) σ q n v


theorem getLsbD_updateSubrange' {w : Nat} (x : BitVec w) (start len : Nat) (y : BitVec len) (b : Nat) :
    (Sail.BitVec.updateSubrange' x start len y).getLsbD b =
      if start ≤ b ∧ b < start + len then (decide (b < w) && y.getLsbD (b - start)) else x.getLsbD b := by
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.zeroExtend_eq_setWidth]
  by_cases hbw : b < w
  · split
    · rename_i h
      simp [hbw, show ¬ b < start by omega, show b - start < len by omega, show b - start < w by omega]
    · rename_i h
      by_cases h1 : b < start
      · simp [hbw, h1]
      · have : ¬ b - start < len := by omega
        simp [hbw, h1, this, BitVec.getLsbD_of_ge y (b - start) (by omega)]
  · have := BitVec.getLsbD_of_ge x b (by omega)
    split <;> simp [hbw, this]


/-- `checked_mem_read` for any access type and ordering/reservation flags, given that the PMA/PMP
check passes (`hinfo`) and the flags select an accepted read kind (`hrk`). -/
theorem checked_mem_read_gen {σ : SState} (hm : MemEnv σ) (a : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (hwrap : a.toNat + w < 2 ^ 64)
    (hio : NoMMIO σ a w) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j))
    (acc : MemoryAccessType mem_payload) (aq rl res : Bool) {rk : read_kind}
    (hrk : read_kind_of_flags aq rl res = pure rk) (hgood : GoodRK rk) {info : Phys_Mem_Access_Info}
    (hinfo : check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w res σ = .ok (.Ok info) σ) :
    ∃ v : BitVec (8 * w), checked_mem_read acc .PBMT_PMA .Machine (.Physaddr a) w aq rl
        res false σ = .ok (.Ok (v, ())) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨N, sw, hsplit, hNsw, hsw⟩ := split_misaligned_ok (σ := σ) (.Physaddr a) w hw
    info.granule_size_exp info.splittable
  simp only [checked_mem_read, LeanRV64D.SailME.run, PreSail.PreSailME.run, untilFuelM,
    ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, EStateM.bind, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, EStateM.map, Functor.map, hinfo, hsplit, hrk,
    pure, ExceptT.pure, EStateM.pure, misaligned_order, sys_misaligned_order_decreasing,
    Bool.false_eq_true, ↓reduceIte]
  generalize hL : (untilFuelM.go (m := LeanRV64D.Defs.SailME (Sail.Result (BitVec (8 * w) × Unit) (physaddr × ExceptionType))) _ _ _ _) = L
  have hN : 0 < N := by rcases hw with rfl | rfl | rfl | rfl <;> (rcases N with _ | N <;> simp_all)
  obtain ⟨y, σ', hy, hQ⟩ : ∃ y σ', L.run σ = .ok (.ok y) σ' ∧ (σ' = σ ∧
      ∀ b < 8 * w, y.1.getLsbD b = (f (b / 8)).getLsbD (b % 8)) := by
    rw [← hL]
    refine go_inv _ _ (fun k x σ' => σ' = σ ∧ x.2.1 = false ∧ x.2.2 = k ∧ k < N ∧
        ∀ b < 8 * k * sw, x.1.getLsbD b = (f (b / 8)).getLsbD (b % 8)) _ N ?_ ?_ N 0 _ σ ?_ (by simp)
    · intro k x σ' ⟨hσ, hfin, hk, hkN, hbits⟩
      subst hσ
      obtain ⟨d, fin, i⟩ := x
      simp only at hfin hk; subst hfin hk
      have hisw : i * sw + sw ≤ w := by
        rw [← hNsw, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hkN
      have haddr : Sail.BitVec.addInt (bits_of_physaddr (.Physaddr a)) ((i : Int) * (sw : Int)) =
          a + BitVec.ofNat 64 (i * sw) := by
        simp [Sail.BitVec.addInt, bits_of_physaddr, ← Int.natCast_mul]
        rfl
      generalize himk : i * sw = m at haddr hisw
      have hq : (a + BitVec.ofNat 64 m).toNat = a.toNat + m := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨v, hv, hvb⟩ := read_ram_gen hgood (a + BitVec.ofNat 64 m) sw (fun j => f (m + j))
        (fun j hj => by rw [hq, Nat.add_assoc]; exact hb _ (by omega))
      have hmm := within_mmio_readable_false (hio.sub (q := a + BitVec.ofNat 64 m) (sw := sw)
        (by omega) (by omega)) (by omega) hsw
      simp only [Int.toNat_natCast, haddr, ExceptT.run, EStateM.bind, EStateM.map, LeanRV64D.assert,
        PreSail.assert, pure, pmpCheck_eq hm, hmm, hv, ExceptT.bindCont, EStateM.pure, if_true, ↓reduceIte,
        Bool.false_eq_true]
      refine ⟨_, _, rfl, ?_⟩
      have e1 : ((8 : Int) * i * sw).toNat = 8 * m := by
        rw [show (8 : Int) * i * sw = ((8 * (i * sw) : Nat) : Int) by push_cast; (try rw [Int.mul_assoc]),
          Int.toNat_natCast, himk]
      have e2 : ((8 : Int) * (i + 1) * sw - 1).toNat = 8 * m + 8 * sw - 1 := by
        rw [show (8 : Int) * (i + 1) * sw - 1 = ((8 * (i * sw) + 8 * sw - 1 : Nat) : Int) by
          rw [Int.natCast_sub (by omega)]; push_cast; (try rw [Int.mul_assoc, Int.add_mul, Int.mul_add, Int.one_mul]),
          Int.toNat_natCast, himk]
      have e3 : ((8 : Int) * N * sw).toNat = 8 * w := by
        rw [show (8 : Int) * N * sw = ((8 * (N * sw) : Nat) : Int) by push_cast; (try rw [Int.mul_assoc]),
          Int.toNat_natCast, hNsw]
      simp only [Sail.BitVec.updateSubrange]
      have e4 : ((N : Int) - 1).toNat = N - 1 := by omega
      have e5 : ((i : Int) + 1).toNat = i + 1 := by omega
      have hbit : ∀ b, b < 8 * (m + sw) →
          (BitVec.setWidth ((8 : Int) * N * sw).toNat
            (Sail.BitVec.updateSubrange' (BitVec.setWidth (8 * N * sw) d) ((8 : Int) * i * sw).toNat
              (((8 : Int) * (i + 1) * sw - 1).toNat - ((8 : Int) * i * sw).toNat + 1)
              (BitVec.setWidth (((8 : Int) * (i + 1) * sw - 1).toNat - ((8 : Int) * i * sw).toNat + 1) v))).getLsbD b
            = (f (b / 8)).getLsbD (b % 8) := by
        intro b hb
        simp only [BitVec.getLsbD_setWidth, getLsbD_updateSubrange', e1, e2, e3]
        have hlen : 8 * m + 8 * sw - 1 - 8 * m + 1 = 8 * sw := by omega
        rw [hlen]
        have hw8 : b < 8 * w := by omega
        have hNw : 8 * N * sw = 8 * w := by rw [Nat.mul_assoc, hNsw]
        by_cases hr : 8 * m ≤ b ∧ b < 8 * m + 8 * sw
        · rw [if_pos hr]
          have hv' := hvb (b - 8 * m) (by omega)
          have h1 : m + (b - 8 * m) / 8 = b / 8 := by omega
          have h2 : (b - 8 * m) % 8 = b % 8 := by omega
          rw [h1, h2] at hv'
          simpa [hw8, hNw, show b - 8 * m < 8 * sw by omega] using hv'
        · rw [if_neg hr]
          have := hbits b (by rw [Nat.mul_assoc, himk]; omega)
          simp [hw8, hNw, this]
      by_cases hlast : i = N - 1
      · left
        have hT : (i == N - 1) = true := by simp [hlast]
        simp only [e4, hT, ↓reduceIte]
        refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun b hb => hbit b ?_⟩
        have : (i + 1) * sw = N * sw := by rw [hlast, Nat.sub_add_cancel hN]
        have : m + sw = w := by rw [← himk, ← hNsw, ← this, Nat.succ_mul]
        omega
      · right
        have hne : (i == N - 1) = false := by simpa using hlast
        simp only [e4, hne, e5, Bool.false_eq_true, ↓reduceIte]
        have hi1 : i + 1 < N := by omega
        refine ⟨by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial,
          by first | rfl | trivial, hi1, fun b hb => hbit b ?_⟩
        rw [← himk, Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at *
        exact hb
    · intro k x σ' h; exact h.2.2.2.1
    · exact ⟨rfl, rfl, rfl, hN, fun b hb => by simp at hb⟩
  obtain ⟨rfl, hyb⟩ := hQ
  simp only [ExceptT.run] at hy
  simp only [hy, EStateM.pure, default_meta]
  refine ⟨_, rfl, fun b hb => ?_⟩
  have hw8 : b < (8 * (N : Int) * sw).toNat := by
    rw [show (8 : Int) * N * sw = ((8 * (N * sw) : Nat) : Int) by push_cast; (try rw [Int.mul_assoc]),
      Int.toNat_natCast, hNsw]; exact hb
  have h1 := hyb b hb
  have hb2 : b < 8 * (N : Int).toNat * (sw : Int).toNat := by simp only [Int.toNat_natCast]; rw [Nat.mul_assoc, hNsw]; exact hb
  simp only [BitVec.getLsbD_setWidth, hb, hw8, hb2, decide_true, Bool.true_and]
  exact h1

theorem checked_mem_read_ok {σ : SState} (hm : MemEnv σ) (a : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (hwrap : a.toNat + w < 2 ^ 64)
    (hp : PmaOk σ a w PMA.readable) (hio : NoMMIO σ a w) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), checked_mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) w false false
        false false σ = .ok (.Ok (v, ())) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨info, hinfo⟩ := check_pma_ok (Or.inl ⟨rfl, rfl⟩) hp
  exact checked_mem_read_gen hm a w hw hwrap hio f hb _ false false false rfl (Or.inl rfl) hinfo

theorem page_mask_eq (hi : Nat) (z : BitVec (hi - 0 + 1)) (hhi : hi = 11) (hz : z = 0#_) :
    Sail.BitVec.updateSubrange (ones : BitVec 64) hi 0 z = 0xFFFFFFFFFFFFF000#64 := by
  subst hhi; subst hz; decide

theorem split_on_page_boundary_ok {σ : SState} (x : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) : ∃ r, split_on_page_boundary x w σ = .ok r σ := by
  simp only [split_on_page_boundary, LeanRV64D.Functions.pagesize_bits]
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    rw [page_mask_eq _ _ (by decide) (by rfl)] at h
    simp only [Sail.BitVec.subInt, Sail.BitVec.addInt, beq_iff_eq] at h
    have e : ((3 : Int) - 1).toNat = 2 := by decide
    have key : 8 - w < (BitVec.extractLsb 2 0 x).toNat := by
      rw [← BitVec.toNat_ofNat (w := 3) (8 - w) |>.trans (Nat.mod_eq_of_lt (by omega))]
      rw [← BitVec.lt_def]
      rcases hw with rfl | rfl | rfl | rfl
      · exfalso; apply h; bv_decide
      all_goals bv_decide
    have key' : (2 : Int) ^ 3 - Sail.BitVec.toNatInt (Sail.BitVec.extractLsb x ((3 : Int) - 1).toNat 0) < w := by
      have ee : (BitVec.extractLsb ((3 : Int) - 1).toNat 0 x).toNat = (BitVec.extractLsb 2 0 x).toNat := rfl
      simp only [Sail.BitVec.toNatInt, Sail.BitVec.extractLsb, ee, Int.ofNat_eq_natCast]; omega
    simp only [bind, EStateM.bind, LeanRV64D.assert, PreSail.assert]
    rw [if_pos ?hc]
    · exact ⟨_, rfl⟩
    · exact decide_eq_true key'

/-- The conditions under which a `w`-byte access at `a` reads/writes plain RAM in Sail. -/
structure Access (σ : SState) (a : BitVec 64) (w : Nat) (perm : PMA → Bool) : Prop where
  width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8
  nowrap : a.toNat + w < 2 ^ 64
  pma : PmaOk σ a w perm
  nommio : NoMMIO σ a w

theorem mem_read_ok {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hacc : Access σ a w PMA.readable) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), mem_read (.Load .Data) .PBMT_PMA (.Physaddr a) w false false false σ =
        .ok (.Ok v) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨v, hv, hvb⟩ := checked_mem_read_ok hm a w hacc.width hacc.nowrap hacc.pma hacc.nommio f hb
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  refine ⟨v, ?_, hvb⟩
  simp [mem_read, mem_read_priv, mem_read_priv_meta, bind, EStateM.bind, readReg_of_get hm1,
    readReg_of_get he.priv, effectivePrivilege, hm2, hv, MemoryOpResult_drop_meta, pure, EStateM.pure]

theorem translate_and_read_value_ok {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64}
    {w : Nat} (hacc : Access σ a w PMA.readable) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), translate_and_read_value (.Virtaddr a) w (.Load .Data) false false false σ =
        .ok (.Ok (.Physaddr a, v)) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨v, hv, hvb⟩ := mem_read_ok he hm hacc f hb
  refine ⟨v, ?_, hvb⟩
  simp [translate_and_read_value, bind, EStateM.bind, translateAddr_eq he hm a (.Load .Data) rfl, hv, pure,
    EStateM.pure]

theorem vmem_read_addr_ok {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64}
    {w : Nat} (hacc : Access σ a w PMA.readable) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), vmem_read_addr (.Virtaddr a) w (.Load .Data) false false false σ =
        .ok (.Ok v) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨v, hv, hvb⟩ := translate_and_read_value_ok he hm hacc f hb
  obtain ⟨r, hr⟩ := split_on_page_boundary_ok (σ := σ) a w hacc.width
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  by_cases hal : is_aligned_vaddr (virtaddr.Virtaddr a) w = true <;>
  · simp [vmem_read_addr, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, translationMode,
      plat_misaligned_exception, is_amo_access, is_vector_access, plat_misaligned_access, bits_of_virtaddr,
      hr, hv, sys_misaligned_order_decreasing, hal, LeanRV64D.Functions.not]
    intro b hb'
    have hw1 : 1 ≤ w := by rcases hacc.width with h | h | h | h <;> omega
    have e : ((8 : Int) * w - 1).toNat = 8 * w - 1 := by omega
    simp only [Sail.BitVec.updateSubrange, getLsbD_updateSubrange', BitVec.getLsbD_setWidth, e]
    rw [if_pos (by omega)]
    have := hvb b hb'
    simp only [Nat.sub_zero, show b < 8 * w by omega, show b < 8 * w - 1 + 1 by omega, decide_true,
      Bool.true_and]
    rw [BitVec.getLsbD_setWidth, e]
    simp only [show b < 8 * w - 1 + 1 by omega, decide_true, Bool.true_and]
    exact this


theorem vmem_read_ok {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ) (rs1 : Reg)
    (off : BitVec 64) {w : Nat} (hacc : Access σ (s.getX rs1 + off) w PMA.readable)
    (f : Nat → BitVec 8) (hb : ∀ j < w, σ.mem.get? ((s.getX rs1 + off).toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), vmem_read (rr rs1) off w (.Load .Data) false false false σ = .ok (.Ok v) σ ∧
      ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨v, hv, hvb⟩ := vmem_read_addr_ok he hm hacc f hb
  refine ⟨v, ?_, hvb⟩
  simp [vmem_read, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    get_transformed_data_addr_eq h he hm, hv]

/-- `x` holds the `n` low bits of little-endian memory starting at `a`. -/
def MemBits (s : State) (a : BitVec 64) (n : Nat) {m : Nat} (x : BitVec m) : Prop :=
  ∀ b < n, x.getLsbD b = (s.mem (a + BitVec.ofNat 64 (b / 8))).getLsbD (b % 8)

theorem MemBits.read8 (s : State) (a : BitVec 64) : MemBits s a 8 (s.read8 a) := by
  intro b hb
  rw [Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]
  simp [State.read8]

theorem MemBits.append {s : State} {a : BitVec 64} {k : Nat} {hi lo : BitVec (8 * k)}
    (hhi : MemBits s (a + BitVec.ofNat 64 k) (8 * k) hi) (hlo : MemBits s a (8 * k) lo) :
    MemBits s a (16 * k) (hi ++ lo) := by
  intro b hb
  rw [BitVec.getLsbD_append]
  by_cases h : b < 8 * k
  · simp only [h, ↓reduceIte]; exact hlo b h
  · simp only [h, ↓reduceIte]
    rw [hhi (b - 8 * k) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have h1 : k + (b - 8 * k) / 8 = b / 8 := by omega
    have h2 : (b - 8 * k) % 8 = b % 8 := by omega
    rw [h1, h2]

theorem MemBits.read16 (s : State) (a : BitVec 64) : MemBits s a 16 (s.read16 a) :=
  MemBits.append (k := 1) (MemBits.read8 s _) (MemBits.read8 s _)

theorem MemBits.read32 (s : State) (a : BitVec 64) : MemBits s a 32 (s.read32 a) :=
  MemBits.append (k := 2) (MemBits.read16 s _) (MemBits.read16 s _)

theorem MemBits.read64 (s : State) (a : BitVec 64) : MemBits s a 64 (s.read64 a) :=
  MemBits.append (k := 4) (MemBits.read32 s _) (MemBits.read32 s _)

theorem MemBits.eq {s : State} {a : BitVec 64} {n : Nat} {x y : BitVec n}
    (hx : MemBits s a n x) (hy : MemBits s a n y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [hx i hi, hy i hi]


/-! ## Loads -/

/-- Memory agreement on the addresses satisfying `dom`: every such byte is present in Sail's memory
map (at its unsigned address) and equals the user-model byte. -/
def RMem (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Prop :=
  ∀ x, dom x → σ.mem.get? x.toNat = some (s.mem x)

def ldWidth : LdOp → Nat
  | .lb | .lbu => 1 | .lh | .lhu => 2 | .lw | .lwu => 4 | .ld => 8

def ldUnsigned : LdOp → Bool
  | .lbu | .lhu | .lwu => true | _ => false

theorem extend_load (s : State) (a : BitVec 64) (op : LdOp) (data : BitVec (8 * ldWidth op))
    (hd : MemBits s a (8 * ldWidth op) data) : extend_value (ldUnsigned op) data = loadValue s op a := by
  cases op
  · have := MemBits.eq hd (MemBits.read8 s a); subst this; rfl
  · have := MemBits.eq hd (MemBits.read16 s a); subst this; rfl
  · have := MemBits.eq hd (MemBits.read32 s a); subst this; rfl
  · have := MemBits.eq hd (MemBits.read64 s a); subst this
    simp only [extend_value, ldUnsigned, loadValue, sign_extend, Sail.BitVec.signExtend]
    exact BitVec.signExtend_eq _
  · have := MemBits.eq hd (MemBits.read8 s a); subst this; rfl
  · have := MemBits.eq hd (MemBits.read16 s a); subst this; rfl
  · have := MemBits.eq hd (MemBits.read32 s a); subst this; rfl

theorem rmem_bytes {dom : BitVec 64 → Prop} {s : State} {σ : SState} (hr : RMem dom s σ)
    {a : BitVec 64} {w : Nat} (hnw : a.toNat + w < 2 ^ 64) (hdom : ∀ j < w, dom (a + BitVec.ofNat 64 j)) :
    ∀ j < w, σ.mem.get? (a.toNat + j) = some (s.mem (a + BitVec.ofNat 64 j)) := by
  intro j hj
  have : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [← this]; exact hr _ (hdom j hj)

theorem execute_load (op : LdOp) (rd rs1 : Reg) (imm : BitVec 12) {dom : BitVec 64 → Prop}
    {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ) (hr : RMem dom s σ)
    (hacc : Access σ (s.getX rs1 + imm.signExtend 64) (ldWidth op) PMA.readable)
    (hdom : ∀ j < ldWidth op, dom (s.getX rs1 + imm.signExtend 64 + BitVec.ofNat 64 j)) :
    execute (.LOAD (imm, rr rs1, rr rd, ldUnsigned op, (ldWidth op : Int))) σ =
      .ok RETIRE_SUCCESS (xwrite rd (loadValue s op (s.getX rs1 + imm.signExtend 64)) σ) := by
  obtain ⟨v, hv, hvb⟩ := vmem_read_ok h he hm rs1 (imm.signExtend 64) hacc _
    (rmem_bytes hr hacc.nowrap hdom)
  have hw8 : ldWidth op ≤ 8 := by cases op <;> decide
  delta execute; dsimp only
  simp only [execute_LOAD, Int.toNat_natCast, sign_extend, Sail.BitVec.signExtend, bind, EStateM.bind,
    LeanRV64D.assert, PreSail.assert, LeanRV64D.Functions.xlen_bytes]
  rw [if_pos ?hc]
  · simp only [EStateM.pure, pure, hv, extend_load s _ op v hvb, RETIRE_SUCCESS]
    simp only [EStateM.bind, rr, wX_bits_eq, EStateM.pure]
  · exact decide_eq_true hw8


/-! ## Stores -/

/-- `mem_write_ea` for any access type and flags, given that the PMA/PMP check passes and the flags
select a write kind. -/
theorem mem_write_ea_gen {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (acc : MemoryAccessType mem_payload) (aq rl con : Bool)
    {wk : write_kind} (hwk : write_kind_of_flags aq rl con = pure wk) {info : Phys_Mem_Access_Info}
    (hinfo : check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w con σ = .ok (.Ok info) σ) :
    mem_write_ea (.Physaddr a) w acc .PBMT_PMA aq rl con σ = .ok (.Ok ()) σ := by
  obtain ⟨N, sw, hsplit, hNsw, hsw⟩ := split_misaligned_ok (σ := σ) (.Physaddr a) w hw
    info.granule_size_exp info.splittable
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  simp only [mem_write_ea, LeanRV64D.SailME.run, PreSail.PreSailME.run, untilFuelM,
    ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, EStateM.bind, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, EStateM.map, Functor.map, hinfo, hsplit, hwk,
    pure, ExceptT.pure, EStateM.pure, misaligned_order, sys_misaligned_order_decreasing,
    Bool.false_eq_true, ↓reduceIte, readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, beq_01, Bool.and_false]
  have hw0 : w ≠ 0 := by rcases hw with h | h | h | h <;> omega
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => hw0 (by rw [← hNsw, h0, Nat.zero_mul]))
  generalize hL : (untilFuelM.go (m := LeanRV64D.Defs.SailME (Sail.Result Unit (physaddr × ExceptionType))) _ _ _ _) = L
  obtain ⟨y, σ', hy, hQ⟩ : ∃ y σ', L.run σ = .ok (.ok y) σ' ∧ σ' = σ := by
    rw [← hL]
    refine go_inv _ _ (fun k x σ' => σ' = σ ∧ x.1 = false ∧ x.2 = k ∧ k < N) _ N ?_ ?_ N 0 _ σ ?_ (by simp)
    · intro k x σ' ⟨hσ, hfin, hk, hkN⟩
      subst hσ
      obtain ⟨fin, i⟩ := x
      simp only at hfin hk; subst hfin; subst hk
      simp only [Int.toNat_natCast, ExceptT.run, EStateM.bind, EStateM.map, LeanRV64D.assert,
        PreSail.assert, pure, pmpCheck_eq hm, ExceptT.bindCont, EStateM.pure, if_true, ↓reduceIte,
        Bool.false_eq_true]
      refine ⟨_, _, rfl, ?_⟩
      have e4 : ((N : Int) - 1).toNat = N - 1 := by omega
      have e5 : ((i : Int) + 1).toNat = i + 1 := by omega
      by_cases hlast : i = N - 1
      · left
        have hT : (i == N - 1) = true := by simp [hlast]
        simp only [e4, hT, ↓reduceIte]
        exact ⟨by first | rfl | trivial, by first | rfl | trivial⟩
      · right
        have hne : (i == N - 1) = false := by simpa using hlast
        simp only [e4, hne, e5, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial,
          by first | rfl | trivial, by omega⟩
    · intro k x σ' h; exact h.2.2.2
    · exact ⟨rfl, rfl, rfl, hN⟩
  subst hQ
  simp only [ExceptT.run] at hy
  simp [hy, EStateM.pure]


theorem mem_write_ea_ok {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hacc : Access σ a w PMA.writable) :
    mem_write_ea (.Physaddr a) w (.Store .Data) .PBMT_PMA false false false σ = .ok (.Ok ()) σ := by
  obtain ⟨info, hinfo⟩ := check_pma_ok (Or.inr ⟨rfl, rfl⟩) hacc.pma
  exact mem_write_ea_gen he hm hacc.width _ false false false rfl hinfo

theorem MemEnv.mem {σ : SState} (h : MemEnv σ) (M : Std.ExtHashMap Nat (BitVec 8)) :
    MemEnv { σ with mem := M } := ⟨h.mstatus, h.pmm, h.pmpcfg, h.pmpaddr, h.pma⟩

theorem NoMMIO.mem {σ : SState} {a : BitVec 64} {w : Nat} (h : NoMMIO σ a w)
    (M : Std.ExtHashMap Nat (BitVec 8)) : NoMMIO { σ with mem := M } a w := h

/-- The memory map after writing the `w` bytes of `data` (little endian) at `a`. -/
def StoreMem (σ : SState) (a : BitVec 64) (w : Nat) (data : BitVec (8 * w)) (k : Nat)
    (M : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ n, M.get? n = if a.toNat ≤ n ∧ n < a.toNat + k then some (data.extractLsb' (8 * (n - a.toNat)) 8)
    else σ.mem.get? n

theorem piece_byte {w : Nat} (data : BitVec (8 * w)) (m sw j hi lo : Nat) (hj : j < sw)
    (_hms : m + sw ≤ w) (hlo : lo = 8 * m) (hhi : hi = 8 * m + 8 * sw - 1) :
    (BitVec.setWidth (8 * sw) (Sail.BitVec.extractLsb data hi lo)).extractLsb' (8 * j) 8 =
      data.extractLsb' (8 * (m + j)) 8 := by
  subst hlo hhi
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Sail.BitVec.extractLsb,
    BitVec.getLsbD_extractLsb]
  simp [ht, show 8 * j + t < 8 * sw by omega, show 8 * m + (8 * j + t) = 8 * (m + j) + t by omega]
  omega

/-- The part of `Access` that `checked_mem_write` needs besides the PMA check. -/
structure RawAccess (σ : SState) (a : BitVec 64) (w : Nat) : Prop where
  width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8
  nowrap : a.toNat + w < 2 ^ 64
  nommio : NoMMIO σ a w

theorem checked_mem_write_gen {σ : SState} (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hacc : RawAccess σ a w) (data : BitVec (8 * w)) (acc : MemoryAccessType mem_payload)
    (aq rl con : Bool) {wk : write_kind} (hwk : write_kind_of_flags aq rl con = pure wk)
    (hgood : GoodWK wk) {info : Phys_Mem_Access_Info}
    (hinfo : check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w con σ = .ok (.Ok info) σ) :
    ∃ M, checked_mem_write (.Physaddr a) w data acc .PBMT_PMA .Machine () aq rl con σ =
      .ok (.Ok true) { σ with mem := M } ∧ StoreMem σ a w data w M := by
  obtain ⟨N, sw, hsplit, hNsw, hsw⟩ := split_misaligned_ok (σ := σ) (.Physaddr a) w hacc.width
    info.granule_size_exp info.splittable
  simp only [checked_mem_write, LeanRV64D.SailME.run, PreSail.PreSailME.run, untilFuelM,
    ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, EStateM.bind, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, EStateM.map, Functor.map, hinfo, hsplit, hwk,
    pure, ExceptT.pure, EStateM.pure, misaligned_order, sys_misaligned_order_decreasing,
    Bool.false_eq_true, ↓reduceIte]
  have hw0 : w ≠ 0 := by rcases hacc.width with h | h | h | h <;> omega
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => hw0 (by rw [← hNsw, h0, Nat.zero_mul]))
  generalize hL : (untilFuelM.go (m := LeanRV64D.Defs.SailME (Sail.Result Bool (physaddr × ExceptionType))) _ _ _ _) = L
  obtain ⟨y, σ', hy, hQ⟩ : ∃ y σ', L.run σ = .ok (.ok y) σ' ∧ (y.2.2 = true ∧
      ∃ M, σ' = { σ with mem := M } ∧ StoreMem σ a w data w M) := by
    rw [← hL]
    refine go_inv _ _ (fun k x σ' => x.1 = false ∧ x.2.1 = k ∧ k < N ∧ x.2.2 = true ∧
        ∃ M, σ' = { σ with mem := M } ∧ StoreMem σ a w data (k * sw) M) _ N ?_ ?_ N 0 _ σ ?_ (by simp)
    · intro k x σ' ⟨hfin, hk, hkN, hws, M, hσ, hM⟩
      subst hσ
      obtain ⟨fin, i, ws⟩ := x
      simp only at hfin hk hws; subst hfin; subst hk; subst hws
      have hisw : i * sw + sw ≤ w := by
        rw [← hNsw, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hkN
      have haddr : Sail.BitVec.addInt (bits_of_physaddr (.Physaddr a)) ((i : Int) * (sw : Int)) =
          a + BitVec.ofNat 64 (i * sw) := by
        simp [Sail.BitVec.addInt, bits_of_physaddr, ← Int.natCast_mul]
        rfl
      have e1 : ((8 : Int) * i * sw).toNat = 8 * (i * sw) := by
        rw [show (8 : Int) * i * sw = ((8 * (i * sw) : Nat) : Int) by push_cast; (try rw [Int.mul_assoc]),
          Int.toNat_natCast]
      have e2 : ((8 : Int) * (i + 1) * sw - 1).toNat = 8 * (i * sw) + 8 * sw - 1 := by
        rw [show (8 : Int) * (i + 1) * sw - 1 = ((8 * (i * sw) + 8 * sw - 1 : Nat) : Int) by
          rw [Int.natCast_sub (by omega)]; push_cast; (try rw [Int.mul_assoc, Int.add_mul, Int.mul_add, Int.one_mul]),
          Int.toNat_natCast]
      have hpb := fun j (hj : j < sw) => piece_byte data (i * sw) sw j _ _ hj hisw e1 e2
      generalize himk : i * sw = m at haddr hisw hpb hM
      have hq : (a + BitVec.ofNat 64 m).toNat = a.toNat + m := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hacc.nowrap; omega
      have hmm := within_mmio_writable_false ((hacc.nommio.sub (q := a + BitVec.ofNat 64 m) (sw := sw)
        (by omega) (by omega)).mem M) (by have := hacc.nowrap; omega) hsw
      obtain ⟨M', hM', hk⟩ := write_ram_gen hgood { σ with mem := M } (a + BitVec.ofNat 64 m) sw
        (BitVec.setWidth (8 * sw) (Sail.BitVec.extractLsb data ((8 : Int) * (i + 1) * sw - 1).toNat
          ((8 : Int) * i * sw).toNat))
      simp only [Int.toNat_natCast, haddr, ExceptT.run, EStateM.bind, EStateM.map, LeanRV64D.assert,
        PreSail.assert, pure, pmpCheck_eq (hm.mem M), hmm, hM', ExceptT.bindCont, EStateM.pure, if_true,
        ↓reduceIte, Bool.false_eq_true, Bool.true_and]
      refine ⟨_, _, rfl, ?_⟩
      have hstore : StoreMem σ a w data (m + sw) M' := by
        intro n
        rw [hk n, hq]
        by_cases h1 : a.toNat + m ≤ n ∧ n < a.toNat + m + sw
        · rw [if_pos h1, if_pos (by omega)]
          rw [show n - (a.toNat + m) = n - a.toNat - m by omega]
          rw [hpb (n - a.toNat - m) (by omega), show m + (n - a.toNat - m) = n - a.toNat by omega]
        · rw [if_neg h1]
          show M.get? n = _
          rw [hM n]
          by_cases h2 : a.toNat ≤ n ∧ n < a.toNat + m
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      have e4 : ((N : Int) - 1).toNat = N - 1 := by omega
      have e5 : ((i : Int) + 1).toNat = i + 1 := by omega
      by_cases hlast : i = N - 1
      · left
        have hT : (i == N - 1) = true := by simp [hlast]
        simp only [e4, hT, ↓reduceIte]
        have : m + sw = w := by
          rw [← himk, ← hNsw, ← Nat.succ_mul, Nat.succ_eq_add_one, hlast, Nat.sub_add_cancel hN]
        rw [this] at hstore
        exact ⟨by first | rfl | trivial, by first | rfl | trivial, M', rfl, hstore⟩
      · right
        have hne : (i == N - 1) = false := by simpa using hlast
        simp only [e4, hne, e5, Bool.false_eq_true, ↓reduceIte]
        have : m + sw = (i + 1) * sw := by rw [← himk, Nat.succ_mul]
        rw [this] at hstore
        exact ⟨by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial, by omega,
          by first | rfl | trivial, M', rfl, hstore⟩
    · intro k x σ' h; exact h.2.2.1
    · exact ⟨rfl, rfl, hN, rfl, σ.mem, rfl, fun n => by rw [Nat.zero_mul, Nat.add_zero, if_neg (by omega)]⟩
  obtain ⟨hy2, M, hσ', hM⟩ := hQ
  subst hσ'
  simp only [ExceptT.run] at hy
  refine ⟨M, ?_, hM⟩
  simp only [hy, EStateM.pure, hy2]


theorem checked_mem_write_ok {σ : SState} (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hacc : Access σ a w PMA.writable) (data : BitVec (8 * w)) :
    ∃ M, checked_mem_write (.Physaddr a) w data (.Store .Data) .PBMT_PMA .Machine () false false false σ =
      .ok (.Ok true) { σ with mem := M } ∧ StoreMem σ a w data w M := by
  obtain ⟨info, hinfo⟩ := check_pma_ok (Or.inr ⟨rfl, rfl⟩) hacc.pma
  exact checked_mem_write_gen hm ⟨hacc.width, hacc.nowrap, hacc.nommio⟩ data _ false false false rfl
    (Or.inl rfl) hinfo


theorem mem_write_value_ok {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hacc : Access σ a w PMA.writable) (data : BitVec (8 * w)) :
    ∃ M, mem_write_value (.Physaddr a) w data (.Store .Data) .PBMT_PMA false false false σ =
      .ok (.Ok true) { σ with mem := M } ∧ StoreMem σ a w data w M := by
  obtain ⟨M, hM, hst⟩ := checked_mem_write_ok hm hacc data
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  refine ⟨M, ?_, hst⟩
  simp only [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, bind, EStateM.bind,
    readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, beq_01, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, hM]

theorem extract_full {w : Nat} (hw : 1 ≤ w) (data : BitVec (8 * w)) :
    BitVec.setWidth (8 * w) (Sail.BitVec.extractLsb data ((8 * (w : Int) - 1).toNat) 0) = data := by
  have e : ((8 : Int) * w - 1).toNat = 8 * w - 1 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, e]
  simp [hi, show i < 8 * w - 1 - 0 + 1 by omega, show i ≤ 8 * w - 1 by omega]
  omega

theorem vmem_write_addr_ok {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hacc : Access σ a w PMA.writable) (data : BitVec (8 * w)) :
    ∃ M, vmem_write_addr (.Virtaddr a) w data (.Store .Data) false false false σ =
      .ok (.Ok true) { σ with mem := M } ∧ StoreMem σ a w data w M := by
  obtain ⟨r, hr⟩ := split_on_page_boundary_ok (σ := σ) a w hacc.width
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  have hea := mem_write_ea_ok he hm hacc
  have htr := translateAddr_eq he hm a (.Store .Data) rfl
  by_cases hal : is_aligned_vaddr (virtaddr.Virtaddr a) w = true <;>
  · simp [vmem_write_addr, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, translationMode,
      plat_misaligned_exception, is_amo_access, is_vector_access, plat_misaligned_access, bits_of_virtaddr,
      hr, sys_misaligned_order_decreasing, hal, LeanRV64D.Functions.not, htr, hea,
      LeanRV64D.assert, PreSail.assert, is_store_conditional]
    rw [extract_full (by rcases hacc.width with h | h | h | h <;> omega)]
    obtain ⟨M, hM, hst⟩ := mem_write_value_ok he hm hacc data
    exact ⟨M, by simp [hM, EStateM.pure, EStateM.bind, ExceptT.bindCont], hst⟩

theorem extractLsb'_extractLsb'' {m : Nat} (u : BitVec m) (i n j : Nat) (hj : j + 8 ≤ n) :
    (u.extractLsb' i n).extractLsb' j 8 = u.extractLsb' (i + j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [BitVec.getLsbD_extractLsb']
  simp [ht, show j + t < n by omega, Nat.add_assoc]

/-- `t` is `s` with the low `n` bytes of `u` written little-endian at `a`. -/
def WS (s t : State) (a : BitVec 64) (n : Nat) {m : Nat} (u : BitVec m) : Prop :=
  ∀ x, t.mem x = if (x - a).toNat < n then u.extractLsb' (8 * (x - a).toNat) 8 else s.mem x

theorem WS.write8 (s : State) (a : BitVec 64) (b : BitVec 8) : WS s (s.write8 a b) a 1 b := by
  intro x
  simp only [State.write8]
  by_cases h : x = a
  · subst h; simp
  · have hne : x.toNat ≠ a.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    have : ¬ (x - a).toNat < 1 := by
      rw [BitVec.toNat_sub]; have := x.isLt; have := a.isLt; omega
    rw [if_neg h, if_neg this]

theorem WS.append {s t t' : State} {a : BitVec 64} {k : Nat} (hk : k ≤ 4) {u : BitVec (16 * k)}
    (h1 : WS s t a k (u.extractLsb' 0 (8 * k)))
    (h2 : WS t t' (a + BitVec.ofNat 64 k) k (u.extractLsb' (8 * k) (8 * k))) :
    WS s t' a (2 * k) u := by
  intro x
  rw [h2 x, h1 x]
  have hsub : (x - (a + BitVec.ofNat 64 k)).toNat = ((x - a).toNat + (2 ^ 64 - k)) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt; have := a.isLt; omega
  have hlt := (x - a).isLt
  by_cases hd : (x - a).toNat < k
  · have : ¬ (x - (a + BitVec.ofNat 64 k)).toNat < k := by rw [hsub]; omega
    simp only [this, ↓reduceIte, hd, show (x - a).toNat < 2 * k by omega]
    rw [extractLsb'_extractLsb'' _ _ _ _ (by omega), Nat.zero_add]
  · by_cases hd2 : (x - a).toNat < 2 * k
    · have e : (x - (a + BitVec.ofNat 64 k)).toNat = (x - a).toNat - k := by rw [hsub]; omega
      simp only [e, show (x - a).toNat - k < k by omega, ↓reduceIte, hd2]
      rw [extractLsb'_extractLsb'' _ _ _ _ (by omega)]
      congr 1; omega
    · have : ¬ (x - (a + BitVec.ofNat 64 k)).toNat < k := by rw [hsub]; omega
      simp only [this, ↓reduceIte, hd, hd2]

theorem WS.write16 (s : State) (a : BitVec 64) (v : BitVec 16) : WS s (s.write16 a v) a 2 v :=
  WS.append (k := 1) (by decide) (WS.write8 _ _ _) (WS.write8 _ _ _)

theorem WS.write32 (s : State) (a : BitVec 64) (v : BitVec 32) : WS s (s.write32 a v) a 4 v :=
  WS.append (k := 2) (by decide) (WS.write16 _ _ _) (WS.write16 _ _ _)

theorem WS.write64 (s : State) (a : BitVec 64) (v : BitVec 64) : WS s (s.write64 a v) a 8 v :=
  WS.append (k := 4) (by decide) (WS.write32 _ _ _) (WS.write32 _ _ _)

def stWidth : StOp → Nat
  | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8

theorem WS.trunc {s t : State} {a : BitVec 64} {n : Nat} {v : BitVec 64} (_hn : 8 * n ≤ 64)
    (h : WS s t a n (v.extractLsb' 0 (8 * n))) : WS s t a n v := by
  intro x; rw [h x]; split
  · rw [extractLsb'_extractLsb'' _ _ _ _ (by omega), Nat.zero_add]
  · rfl

theorem storeValue_ws (s : State) (op : StOp) (a v : BitVec 64) :
    WS s (storeValue s op a v) a (stWidth op) v := by
  cases op
  · exact WS.trunc (by decide) (WS.write8 _ _ _)
  · exact WS.trunc (by decide) (WS.write16 _ _ _)
  · exact WS.trunc (by decide) (WS.write32 _ _ _)
  · exact WS.write64 _ _ _


theorem vmem_write_ok {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ) (rs1 : Reg)
    (off : BitVec 64) {w : Nat} (hacc : Access σ (s.getX rs1 + off) w PMA.writable)
    (data : BitVec (8 * w)) :
    ∃ M, vmem_write (rr rs1) off w data (.Store .Data) false false false σ =
      .ok (.Ok true) { σ with mem := M } ∧ StoreMem σ (s.getX rs1 + off) w data w M := by
  obtain ⟨M, hM, hst⟩ := vmem_write_addr_ok he hm hacc data
  refine ⟨M, ?_, hst⟩
  simp [vmem_write, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    get_transformed_data_addr_eq h he hm, hM]

theorem execute_store (op : StOp) (rs1 rs2 : Reg) (imm : BitVec 12) {s : State} {σ : SState}
    (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hacc : Access σ (s.getX rs1 + imm.signExtend 64) (stWidth op) PMA.writable) :
    ∃ M, execute (.STORE (imm, rr rs2, rr rs1, (stWidth op : Int))) σ =
      .ok RETIRE_SUCCESS { σ with mem := M } ∧
      ∀ n, M.get? n = if (s.getX rs1 + imm.signExtend 64).toNat ≤ n ∧
          n < (s.getX rs1 + imm.signExtend 64).toNat + stWidth op
        then some ((s.getX rs2).extractLsb' (8 * (n - (s.getX rs1 + imm.signExtend 64).toNat)) 8)
        else σ.mem.get? n := by
  have hw8 : stWidth op ≤ 8 := by cases op <;> decide
  delta execute; dsimp only
  simp only [execute_STORE, Int.toNat_natCast, sign_extend, Sail.BitVec.signExtend, bind, EStateM.bind,
    LeanRV64D.assert, PreSail.assert, LeanRV64D.Functions.xlen_bytes]
  rw [if_pos ?hc]
  case hc => exact decide_eq_true hw8
  simp only [EStateM.pure, pure, h.rX]
  obtain ⟨M, hM, hst⟩ := vmem_write_ok h he hm rs1 _ hacc
    (BitVec.setWidth (8 * stWidth op) (Sail.BitVec.extractLsb (s.getX rs2) (↑(stWidth op) * 8 - 1 : Int).toNat 0))
  refine ⟨M, by rw [hM]; rfl, fun n => ?_⟩
  rw [hst n]
  split
  · rename_i hr
    have hj : n - (s.getX rs1 + imm.signExtend 64).toNat < stWidth op := by omega
    generalize n - (s.getX rs1 + imm.signExtend 64).toNat = j at hj ⊢
    congr 1
    have e : ((stWidth op : Int) * 8 - 1).toNat = 8 * stWidth op - 1 := by
      have : 1 ≤ stWidth op := by cases op <;> decide
      omega
    apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Sail.BitVec.extractLsb,
      BitVec.getLsbD_extractLsb, e]
    simp [ht, show 8 * j + t < 8 * stWidth op by omega, show 8 * j + t < 8 * stWidth op - 1 + 1 by omega,
      show 8 * j + t ≤ 8 * stWidth op - 1 by omega]
  · rfl


/-! ## Instruction-level refinement for loads and stores -/

theorem MemEnv.frame {σ σ' : SState} (h : MemEnv σ) (hf : SameCfg σ σ') : MemEnv σ' where
  mstatus := by rw [hf _ rfl (by decide) (by decide)]; exact h.mstatus
  pmm := by rw [hf _ rfl (by decide) (by decide)]; exact h.pmm
  pmpcfg := by rw [hf _ rfl (by decide) (by decide)]; exact h.pmpcfg
  pmpaddr := by rw [hf _ rfl (by decide) (by decide)]; exact h.pmpaddr
  pma := by rw [hf _ rfl (by decide) (by decide)]; exact h.pma

theorem Access.frame {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : Access σ a w perm) (hf : SameCfg σ σ') : Access σ' a w perm where
  width := h.width
  nowrap := h.nowrap
  pma := by unfold PmaOk; rw [hf _ rfl (by decide) (by decide)]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [hf _ rfl (by decide) (by decide)]; exact hb1, hb2⟩

/-- `sailExecute` around an `execute` step that leaves `nextPC` at the fall-through address and
retires in a state related to `t` (with `t.pc = s.pc`), whose memory map satisfies `P`. -/
theorem sailExecute_gen {ins : instruction} {len : Int} {s t : State} {σ : SState} (h : R s σ)
    (htpc : t.pc = s.pc) (P : Std.ExtHashMap Nat (BitVec 8) → Prop)
    (hx : ∀ σ1 : SState, R s σ1 → SameCfg σ σ1 → σ1.mem = σ.mem →
      σ1.regs.get? nextPC = some (Sail.BitVec.addInt s.pc len) →
      ∃ σ2, execute ins σ1 = .ok RETIRE_SUCCESS σ2 ∧ R t σ2 ∧ SameCfg σ1 σ2 ∧
        σ2.regs.get? nextPC = some (Sail.BitVec.addInt s.pc len) ∧ P σ2.mem) :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R (t.next (BitVec.ofInt 64 len)) σ' ∧
      SameCfg σ σ' ∧ P σ'.mem ∧ sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) }
  have h1 : R s σ1 := h.insert_other rfl (by decide) _
  obtain ⟨σ2, hx, h2, hc2, hn, hP⟩ :=
    hx σ1 h1 (SameCfg.insert_nextPC σ _) rfl (by simp [σ1])
  refine ⟨{ σ2 with regs := σ2.regs.insert PC (Sail.BitVec.addInt s.pc len) }, ?_, ?_, ?_, hP, ?_⟩
  · simp only [sailExecute, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hn]
  · constructor
    · intro r
      rw [xread_insert_other r rfl]
      exact h2.x r
    · simp [Sail.BitVec.addInt, State.next, htpc]
  · exact ((SameCfg.insert_nextPC σ _).trans hc2).trans (SameCfg.insert_PC σ2 _)
  · simp only [sailExecute1, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hn]


theorem storeValue_regs (s : State) (op : StOp) (a v : BitVec 64) :
    (storeValue s op a v).x = s.x ∧ (storeValue s op a v).pc = s.pc := by
  cases op <;> simp [storeValue, State.write64, State.write32, State.write16, State.write8]

theorem R.store {s : State} {σ : SState} (h : R s σ) (op : StOp) (a v : BitVec 64)
    (M : Std.ExtHashMap Nat (BitVec 8)) : R (storeValue s op a v) { σ with mem := M } where
  x r := by
    have : (storeValue s op a v).getX r = s.getX r := by
      unfold State.getX; rw [(storeValue_regs s op a v).1]
    rw [this]; exact h.x r
  pc := by rw [(storeValue_regs s op a v).2]; exact h.pc

theorem rmem_store {dom : BitVec 64 → Prop} {s t : State} {σ : SState} (hr : RMem dom s σ)
    {a v : BitVec 64} {w : Nat} (hnw : a.toNat + w < 2 ^ 64) {M : Std.ExtHashMap Nat (BitVec 8)}
    (hM : ∀ n, M.get? n = if a.toNat ≤ n ∧ n < a.toNat + w then some (v.extractLsb' (8 * (n - a.toNat)) 8)
      else σ.mem.get? n)
    (hws : WS s t a w v) : ∀ x, dom x → M.get? x.toNat = some (t.mem x) := by
  intro x hx
  rw [hM, hws x]
  have hd : (x - a).toNat = (2 ^ 64 - a.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub x a
  have := x.isLt
  by_cases c : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + w
  · rw [if_pos c, if_pos (by omega), show (x - a).toNat = x.toNat - a.toNat by omega]
  · rw [if_neg c, if_neg (by omega)]; exact hr x hx

/-- The Sail instruction for a user-model load or store; `none` for every other instruction. -/
noncomputable def toSailMem : Instr → Option instruction
  | .load op rd rs1 imm => some (.LOAD (imm, rr rs1, rr rd, ldUnsigned op, (ldWidth op : Int)))
  | .store op rs1 rs2 imm => some (.STORE (imm, rr rs2, rr rs1, (stWidth op : Int)))
  | _ => none

/-- What a load or store needs of the Sail state: the accessed bytes are a permitted, non-MMIO,
non-wrapping physical-memory access (`Access`), and a load reads only bytes covered by `RMem dom`. -/
def MemOk (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Instr → Prop
  | .load op _ rs1 imm =>
    Access σ (s.getX rs1 + imm.signExtend 64) (ldWidth op) PMA.readable ∧
      ∀ j < ldWidth op, dom (s.getX rs1 + imm.signExtend 64 + BitVec.ofNat 64 j)
  | .store op rs1 _ imm => Access σ (s.getX rs1 + imm.signExtend 64) (stWidth op) PMA.writable
  | _ => True

/-- **Refinement of loads and stores.** Every integer load and store of the user model, of any width
and at any (also misaligned) address, is refined by Sail's `execute_LOAD` / `execute_STORE`: started
in related states, Sail retires, the resulting states are again related, the environment invariants
are preserved, and Sail's memory map still agrees with the user memory on `dom`. -/
theorem exec_refines_mem {i : Instr} {ins : instruction} (hi : toSailMem i = some ins) (len : Int)
    {dom : BitVec 64 → Prop} {s s' : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hr : RMem dom s σ) (hok : MemOk dom s σ i) (hs : exec i (BitVec.ofInt 64 len) s = .ok s') :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ Env σ' ∧ MemEnv σ' ∧
      RMem dom s' σ' ∧ SameCfg σ σ' ∧ sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  cases i <;> simp only [toSailMem, reduceCtorEq, Option.some.injEq] at hi <;> subst hi <;>
    simp only [exec, pure, Except.pure, Except.ok.injEq] at hs <;> subst hs
  case load op rd rs1 imm =>
    obtain ⟨hacc, hdom⟩ := hok
    let t := s.setX rd (loadValue s op (s.getX rs1 + imm.signExtend 64))
    have htpc : t.pc = s.pc := by simp only [t, State.setX]; split <;> rfl
    have htmem : t.mem = s.mem := by simp only [t, State.setX]; split <;> rfl
    obtain ⟨σ', hx, hR, hc, hP, h1⟩ := sailExecute_gen (t := t) h htpc
      (fun M => ∀ x, dom x → M.get? x.toNat = some (t.mem x)) (fun σ1 h1 hc1 hmem1 hn1 => by
        refine ⟨_, execute_load op rd rs1 imm h1 (he.frame hc1) (hm.frame hc1)
          (fun x hx => by rw [hmem1]; exact hr x hx) (hacc.frame hc1) hdom,
          h1.setX rd _, SameCfg.xwrite _ _ _, by rw [xwrite_get_nextPC, hn1], ?_⟩
        intro x hx; rw [xwrite_mem, hmem1, htmem]; exact hr x hx)
    exact ⟨σ', hx, hR, he.frame hc, hm.frame hc, hP, hc, h1⟩
  case store op rs1 rs2 imm =>
    let t := storeValue s op (s.getX rs1 + imm.signExtend 64) (s.getX rs2)
    obtain ⟨σ', hx, hR, hc, hP, h1⟩ := sailExecute_gen (t := t) h (storeValue_regs ..).2
      (fun M => ∀ x, dom x → M.get? x.toNat = some (t.mem x)) (fun σ1 h1 hc1 hmem1 hn1 => by
        obtain ⟨M, hM, hst⟩ := execute_store op rs1 rs2 imm h1 (he.frame hc1) (hm.frame hc1)
          (hok.frame hc1)
        refine ⟨_, hM, h1.store _ _ _ M, fun _ _ _ _ => rfl, hn1, ?_⟩
        rw [hmem1] at hst
        exact rmem_store hr hok.nowrap hst (storeValue_ws _ _ _ _))
    exact ⟨σ', hx, hR, he.frame hc, hm.frame hc, hP, hc, h1⟩

end RV64.User.SailRefine
