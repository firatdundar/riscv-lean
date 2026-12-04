import RISCV.UserSail.Mem

/-!
# Refinement against Sail: the A extension (AMOs, LR/SC)

`exec_refines_amo`: every user-model AMO (swap/add/xor/and/or/min/max/minu/maxu, `.w` and `.d`),
`lr` and `sc` is refined by Sail's `execute_AMO` / `execute_LOADRES` / `execute_STORECON`, for any
`aq`/`rl` bits (the user model has none), preserving `R`, `Env`, `MemEnv` and `RMem dom`.

* Alignment: the user model throws `.misalignedAtomic` on a misaligned address and Sail raises an
  access fault (`plat_misaligned_access.amo/lrsc`), so in the success case the access is naturally
  aligned; the alignment hypothesis of the Sail-side lemmas is *derived* from the user step.
* PMA: an aligned atomic access never takes the misaligned path; the PMA region must grant the
  atomic-specific permission (`lrPerm`/`scPerm`: readable/writable and reservable; `amoPerm`:
  readable, writable and `pma_allows_atomic_op`).
* Reservations: Sail's `load_reservation`/`cancel_reservation`/`match_reservation` are opaque axioms.
  LR/SC are proved under `ResvNop` (load/cancel leave the Sail state unchanged), and `sc` under the
  per-step hypothesis `match_reservation a = (s.reservation == some a)` (in `AmoOk`). Both branches of
  `sc` (success and failure) are covered.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace RV64.User.SailRefine

/-! ## PMA checks for aligned atomic accesses -/

/-- The PMA region covering `[a, a+w)` grants `perm`. (Unlike `PmaOk`, no condition on misaligned
exceptions: atomic accesses are naturally aligned, so the misaligned-access path is never taken.) -/
def PmaAllows (σ : SState) (a : BitVec 64) (w : Nat) (perm : PMA → Bool) : Prop :=
  ∃ regs r, σ.regs.get? pma_regions = some regs ∧ matching_pma_region regs (.Physaddr a) w = some r ∧
    perm r.attributes = true

theorem aligned_paddr {a : BitVec 64} {w : Nat} (hal : a.toNat % w = 0) :
    is_aligned_paddr (.Physaddr a) w = true := by
  simp only [is_aligned_paddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, beq_iff_eq]
  rw [← Int.ofNat_tmod]; exact_mod_cast hal

theorem aligned_vaddr {a : BitVec 64} {w : Nat} (hal : a.toNat % w = 0) :
    is_aligned_vaddr (.Virtaddr a) w = true := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, beq_iff_eq]
  rw [← Int.ofNat_tmod]; exact_mod_cast hal

def lrPerm (p : PMA) : Bool := p.readable && (p.reservability != .RsrvNone)
def scPerm (p : PMA) : Bool := p.writable && (p.reservability != .RsrvNone)
def amoPerm (op : amoop) (w : Nat) (p : PMA) : Bool :=
  p.readable && (p.writable && pma_allows_atomic_op p.atomic_support op w)

set_option hygiene false in
/-- Shared proof of the three aligned atomic PMA checks. -/
macro "pma_atomic" : tactic => `(tactic| (
  obtain ⟨regs, r, h1, h2, h3⟩ := hp
  simp [pmaCheck, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    readReg_of_get h1, h2, override_PMA, LeanRV64D.assert, PreSail.assert,
    LeanRV64D.Functions.not, mag_pma_check, is_mag_applicable_access, aligned_paddr hal]
  simp [lrPerm, scPerm, amoPerm] at h3
  simp [h3, EStateM.bind, EStateM.map, EStateM.pure, ExceptT.bindCont]))

theorem pmaCheck_lr {σ : SState} {a : BitVec 64} {w : Nat} (aq rl : Bool) (hal : a.toNat % w = 0)
    (hp : PmaAllows σ a w lrPerm) :
    pmaCheck (.Physaddr a) w (.LoadReserved (aq, rl, .Data)) .PBMT_PMA true σ =
      .ok (.Ok ⟨.CannotSplit, 0⟩) σ := by pma_atomic

theorem pmaCheck_sc {σ : SState} {a : BitVec 64} {w : Nat} (aq rl : Bool) (hal : a.toNat % w = 0)
    (hp : PmaAllows σ a w scPerm) :
    pmaCheck (.Physaddr a) w (.StoreConditional (aq, rl, .Data)) .PBMT_PMA true σ =
      .ok (.Ok ⟨.CannotSplit, 0⟩) σ := by pma_atomic

theorem pmaCheck_amo {σ : SState} {a : BitVec 64} {w : Nat} (op : amoop) (aq rl : Bool)
    (hal : a.toNat % w = 0) (hp : PmaAllows σ a w (amoPerm op w)) :
    pmaCheck (.Physaddr a) w (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA true σ =
      .ok (.Ok ⟨.CannotSplit, 0⟩) σ := by pma_atomic

theorem check_pma_of_pmaCheck {σ : SState} {acc : MemoryAccessType mem_payload} {a : BitVec 64}
    {w : Nat} {info : Phys_Mem_Access_Info}
    (h : pmaCheck (.Physaddr a) w acc .PBMT_PMA true σ = .ok (.Ok info) σ) :
    check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w true σ = .ok (.Ok info) σ := by
  simp [check_pma_with_pmp_priority, bind, EStateM.bind, h, pure, EStateM.pure]

/-- An aligned atomic access of `w ∈ {4, 8}` bytes at `a` that the PMA grants `perm` and that is
plain RAM (not MMIO, not wrapping past `2^64`). -/
structure AtomAccess (σ : SState) (a : BitVec 64) (w : Nat) (perm : PMA → Bool) : Prop where
  width : w = 4 ∨ w = 8
  aligned : a.toNat % w = 0
  nowrap : a.toNat + w < 2 ^ 64
  pma : PmaAllows σ a w perm
  nommio : NoMMIO σ a w

theorem AtomAccess.w1248 {σ : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : AtomAccess σ a w perm) : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
  rcases h.width with h | h <;> simp [h]

theorem AtomAccess.raw {σ : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : AtomAccess σ a w perm) : RawAccess σ a w := ⟨h.w1248, h.nowrap, h.nommio⟩

theorem rk_reserved (aq rl : Bool) : ∃ rk, read_kind_of_flags aq (aq && rl) true = pure rk ∧ GoodRK rk := by
  cases aq <;> cases rl <;> exact ⟨_, rfl, by simp [GoodRK]⟩

theorem wk_conditional (aq rl : Bool) :
    ∃ wk, write_kind_of_flags (aq && rl) rl true = pure wk ∧ GoodWK wk := by
  cases aq <;> cases rl <;> exact ⟨_, rfl, by simp [GoodWK]⟩

/-- `mem_read` with the reservation flag set (as used by `lr` and AMOs). -/
theorem mem_read_res {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (hwrap : a.toNat + w < 2 ^ 64) (hio : NoMMIO σ a w)
    (acc : MemoryAccessType mem_payload) (aq rl : Bool) {info : Phys_Mem_Access_Info}
    (hinfo : check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w true σ = .ok (.Ok info) σ)
    (f : Nat → BitVec 8) (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), mem_read acc .PBMT_PMA (.Physaddr a) w aq (aq && rl) true σ =
        .ok (.Ok v) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  obtain ⟨rk, hrk, hgood⟩ := rk_reserved aq rl
  obtain ⟨v, hv, hvb⟩ := checked_mem_read_gen hm a w hw hwrap hio f hb acc aq (aq && rl) true hrk hgood hinfo
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  refine ⟨v, ?_, hvb⟩
  cases aq <;> simp only [Bool.false_and, Bool.true_and] at hv ⊢ <;>
  · simp [mem_read, mem_read_priv, mem_read_priv_meta, bind, EStateM.bind, readReg_of_get hm1,
      readReg_of_get he.priv, effectivePrivilege, hm2, hv, MemoryOpResult_drop_meta, pure, EStateM.pure]

theorem mem_write_ea_con {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (acc : MemoryAccessType mem_payload) (aq rl : Bool)
    {info : Phys_Mem_Access_Info}
    (hinfo : check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w true σ = .ok (.Ok info) σ) :
    mem_write_ea (.Physaddr a) w acc .PBMT_PMA (aq && rl) rl true σ = .ok (.Ok ()) σ := by
  obtain ⟨wk, hwk, _⟩ := wk_conditional aq rl
  exact mem_write_ea_gen he hm hw acc _ _ _ hwk hinfo

theorem mem_write_value_con {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (hacc : RawAccess σ a w) (acc : MemoryAccessType mem_payload) (aq rl : Bool)
    {info : Phys_Mem_Access_Info}
    (hinfo : check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a) w true σ = .ok (.Ok info) σ)
    (data : BitVec (8 * w)) :
    ∃ M, mem_write_value (.Physaddr a) w data acc .PBMT_PMA (aq && rl) rl true σ =
      .ok (.Ok true) { σ with mem := M } ∧ StoreMem σ a w data w M := by
  obtain ⟨wk, hwk, hgood⟩ := wk_conditional aq rl
  obtain ⟨M, hM, hst⟩ := checked_mem_write_gen hm hacc data acc _ _ _ hwk hgood hinfo
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  refine ⟨M, ?_, hst⟩
  simp only [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, bind, EStateM.bind,
    readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, beq_01, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, hM]

/-! ## AMOs -/

/-- Sail's AMO result (`execute_AMO`, non-CAS ops), `rs2_val` first. -/
def sailAmo {n : Nat} (op : amoop) (rs2_val loaded : BitVec n) : BitVec n :=
  match op with
  | .AMOSWAP => rs2_val
  | .AMOADD => (rs2_val + loaded)
  | .AMOXOR => (rs2_val ^^^ loaded)
  | .AMOAND => (rs2_val &&& loaded)
  | .AMOOR => (rs2_val ||| loaded)
  | .AMOMIN => (if ((zopz0zI_s rs2_val loaded) : Bool) then rs2_val else loaded)
  | .AMOMAX => (if ((zopz0zK_s rs2_val loaded) : Bool) then rs2_val else loaded)
  | .AMOMINU => (if ((zopz0zI_u rs2_val loaded) : Bool) then rs2_val else loaded)
  | .AMOMAXU => (if ((zopz0zK_u rs2_val loaded) : Bool) then rs2_val else loaded)
  | .AMOCAS => rs2_val

theorem execute_amo_core (op : amoop) (hop : op ≠ .AMOCAS) (aq rl : Bool) (rd rs1 rs2 : Reg)
    {w : Nat} {dom : BitVec 64 → Prop} {s : State} {σ : SState} (h : R s σ) (he : Env σ)
    (hm : MemEnv σ) (hr : RMem dom s σ) (hacc : AtomAccess σ (s.getX rs1) w (amoPerm op w))
    (hdom : ∀ j < w, dom (s.getX rs1 + BitVec.ofNat 64 j)) :
    ∃ (v : BitVec (8 * w)) (M : Std.ExtHashMap Nat (BitVec 8)), MemBits s (s.getX rs1) (8 * w) v ∧
      execute (.AMO (op, aq, rl, rr rs2, rr rs1, (w : Int), rr rd)) σ =
        .ok RETIRE_SUCCESS (xwrite rd (sign_extend (BitVec.setWidth (w * 8) v)) { σ with mem := M }) ∧
      StoreMem σ (s.getX rs1) w
        (sign_extend (sailAmo op (trunc (s.getX rs2)) (BitVec.setWidth (w * 8) v))) w M := by
  have hal := hacc.aligned
  have hpc := check_pma_of_pmaCheck (pmaCheck_amo op aq rl hal hacc.pma)
  have htr := translateAddr_eq he hm (s.getX rs1) (.Atomic (op, aq, rl, .Data, .Data)) rfl
  have hea := mem_write_ea_con he hm hacc.w1248 (.Atomic (op, aq, rl, .Data, .Data)) aq rl hpc
  obtain ⟨v, hv, hvb⟩ := mem_read_res he hm hacc.w1248 hacc.nowrap hacc.nommio _ aq rl hpc _
    (rmem_bytes hr hacc.nowrap hdom)
  obtain ⟨F, hFF⟩ : ∃ F : BitVec (8 * w) → Std.ExtHashMap Nat (BitVec 8), ∀ data,
      mem_write_value (.Physaddr (s.getX rs1)) w data (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA
        (aq && rl) rl true σ = .ok (.Ok true) { σ with mem := F data } ∧
      StoreMem σ (s.getX rs1) w data w (F data) :=
    ⟨fun d => Classical.choose (mem_write_value_con he hm hacc.raw _ aq rl hpc d),
     fun d => Classical.choose_spec (mem_write_value_con he hm hacc.raw _ aq rl hpc d)⟩
  have hF := fun data => (hFF data).1
  have hz : s.getX rs1 + BitVec.zero 64 = s.getX rs1 := BitVec.add_zero _
  have hgt := get_transformed_data_addr_eq h he hm rs1 (BitVec.zero 64) (.Atomic (op, aq, rl, .Data, .Data)) w
  have hcas : (op == amoop.AMOCAS) = false := by cases op <;> first | rfl | exact absurd rfl hop
  have hw8 : w ≤ 8 := by rcases hacc.width with h | h <;> omega
  have hle : w ≤ (((8 : Nat) : Int) * 2).toNat := by omega
  refine ⟨v, _, fun b hb => hvb b hb, ?_,
    (hFF _).2⟩
  delta execute; dsimp only
  simp (config := {decide := true}) only [execute_AMO, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    LeanRV64D.assert, PreSail.assert, Int.toNat_natCast,
    LeanRV64D.Functions.xlen_bytes, zeros, aligned_vaddr hal, LeanRV64D.Functions.not, htr, hea,
    hv, h.rX, hF, hgt, hz, hcas, hle, hw8, decide_true, decide_eq_true_eq, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [rr, wX_bits_eq, EStateM.pure]
  rfl


/-- The Sail AMO operation of a user-model AMO. -/
def amoToSail : AmoOp → amoop
  | .swap => .AMOSWAP | .add => .AMOADD | .xor => .AMOXOR | .and => .AMOAND | .or => .AMOOR
  | .min => .AMOMIN | .max => .AMOMAX | .minu => .AMOMINU | .maxu => .AMOMAXU

theorem amoToSail_ne_cas (op : AmoOp) : amoToSail op ≠ .AMOCAS := by cases op <;> simp [amoToSail]

theorem toInt_eq_of {n : Nat} {x y : BitVec n} (h1 : ¬ x.toInt < y.toInt) (h2 : ¬ y.toInt < x.toInt) :
    x = y := BitVec.toInt_inj.mp (by omega)

theorem toNat_eq_of {n : Nat} {x y : BitVec n} (h1 : ¬ x.toNat < y.toNat) (h2 : ¬ y.toNat < x.toNat) :
    x = y := BitVec.eq_of_toNat_eq (by omega)

/-- Sail's AMO result (with `rs2` first) is the user model's `evalAmo` (with memory first). -/
theorem sailAmo_eq (op : AmoOp) {n : Nat} (x m : BitVec n) :
    sailAmo (amoToSail op) x m = evalAmo op n m x := by
  cases op <;> simp only [sailAmo, amoToSail, evalAmo]
  · exact BitVec.add_comm x m
  · exact BitVec.xor_comm x m
  · exact BitVec.and_comm x m
  · exact BitVec.or_comm x m
  · simp only [zopz0zI_s, BitVec.slt, decide_eq_true_eq]
    by_cases h1 : x.toInt < m.toInt <;> by_cases h2 : m.toInt < x.toInt <;>
      simp only [h1, h2, if_true, if_false, decide_true, decide_false] <;>
      first | omega | exact (toInt_eq_of h2 h1) | exact (toInt_eq_of h1 h2) | rfl
  · simp only [zopz0zK_s, BitVec.slt, decide_eq_true_eq, gt_iff_lt]
  · simp only [zopz0zI_u, BitVec.ult, Sail.BitVec.toNatInt, decide_eq_true_eq, Int.ofNat_eq_natCast, Int.ofNat_lt]
    by_cases h1 : x.toNat < m.toNat <;> by_cases h2 : m.toNat < x.toNat <;>
      simp only [h1, h2, if_true, if_false, decide_true, decide_false] <;>
      first | omega | exact (toNat_eq_of h2 h1) | exact (toNat_eq_of h1 h2) | rfl
  · simp only [zopz0zK_u, BitVec.ult, Sail.BitVec.toNatInt, decide_eq_true_eq, gt_iff_lt, Int.ofNat_eq_natCast, Int.ofNat_lt]

/-! ### AMOs in user-model terms -/

/-- Access width in bytes of `.w` / `.d`. -/
def wdBytes : Width → Nat | .w => 4 | .d => 8

/-- The value an AMO / `lr` of width `wd` writes to `rd` (sign-extended for `.w`). -/
def amoRd (s : State) (wd : Width) (a : BitVec 64) : BitVec 64 :=
  match wd with | .w => (s.read32 a).signExtend 64 | .d => s.read64 a

/-- The user-model memory after an AMO (as in `exec`). -/
def amoMem (s : State) (op : AmoOp) (wd : Width) (a v : BitVec 64) : State :=
  match wd with
  | .w => s.write32 a (evalAmo op 32 (s.read32 a) (v.extractLsb' 0 32))
  | .d => s.write64 a (evalAmo op 64 (s.read64 a) v)

theorem trunc_eq (x : BitVec 64) (n : Nat) (_hn : n ≤ 64) :
    (trunc (m := n) x : BitVec n) = x.extractLsb' 0 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [trunc, Sail.BitVec.truncate, hi, BitVec.getLsbD_setWidth]

theorem sext_same {n : Nat} (x : BitVec n) : (sign_extend (m := n) x : BitVec n) = x := by
  simp [sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq]

/-- `RMem` after a little-endian store of `v` at `a` that the user model performs as `t`. -/
theorem rmem_store_gen {dom : BitVec 64 → Prop} {s t : State} {σ : SState} (hr : RMem dom s σ)
    {a : BitVec 64} {m w : Nat} {v : BitVec m} (hnw : a.toNat + w < 2 ^ 64)
    {M : Std.ExtHashMap Nat (BitVec 8)}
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

/-- **AMO execute phase.** Sail's `execute_AMO` (any `aq`/`rl`) performs the user model's AMO:
`rd` gets the (sign-extended) old memory word and memory agrees with `amoMem` on `dom`. -/
theorem execute_amo (op : AmoOp) (wd : Width) (aq rl : Bool) (rd rs1 rs2 : Reg)
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hr : RMem dom s σ)
    (hacc : AtomAccess σ (s.getX rs1) (wdBytes wd) (amoPerm (amoToSail op) (wdBytes wd)))
    (hdom : ∀ j < wdBytes wd, dom (s.getX rs1 + BitVec.ofNat 64 j)) :
    ∃ M, execute (.AMO (amoToSail op, aq, rl, rr rs2, rr rs1, (wdBytes wd : Int), rr rd)) σ =
        .ok RETIRE_SUCCESS (xwrite rd (amoRd s wd (s.getX rs1)) { σ with mem := M }) ∧
      ∀ x, dom x → M.get? x.toNat = some ((amoMem s op wd (s.getX rs1) (s.getX rs2)).mem x) := by
  obtain ⟨v, M, hv, hx, hst⟩ := execute_amo_core (amoToSail op) (amoToSail_ne_cas op) aq rl rd rs1 rs2
    h he hm hr hacc hdom
  refine ⟨M, ?_, ?_⟩
  · rw [hx]
    cases wd
    · have e : v = s.read32 (s.getX rs1) := MemBits.eq hv (MemBits.read32 s _)
      subst e; rfl
    · have e : v = s.read64 (s.getX rs1) := MemBits.eq hv (MemBits.read64 s _)
      subst e
      simp only [wdBytes, Nat.reduceMul, BitVec.setWidth_eq] at hx ⊢
      simp [amoRd, sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq]
  · refine rmem_store_gen hr hacc.nowrap hst ?_
    cases wd
    · have e : v = s.read32 (s.getX rs1) := MemBits.eq hv (MemBits.read32 s _)
      subst e
      simp only [wdBytes, amoMem]
      rw [sext_same, trunc_eq _ _ (by decide), sailAmo_eq]
      exact WS.write32 _ _ _
    · have e : v = s.read64 (s.getX rs1) := MemBits.eq hv (MemBits.read64 s _)
      subst e
      simp only [wdBytes, amoMem]
      rw [sext_same, trunc_eq _ _ (by decide), sailAmo_eq]
      simpa [BitVec.extractLsb'_eq_self] using WS.write64 s (s.getX rs1)
        (evalAmo op 64 (s.read64 (s.getX rs1)) (s.getX rs2))

/-! ## LR / SC -/

/-- **Assumption about Sail's reservation oracle.** In the Lean translation of Sail the reservation
primitives `load_reservation`, `cancel_reservation` and `match_reservation` are *axioms* (they are
implemented outside the model, in the C emulator, and the `SequentialState` carries no reservation).
The refinement of `lr`/`sc` is therefore stated under this hypothesis: registering and cancelling a
reservation succeed and leave the Sail state unchanged. (`match_reservation` is constrained per `sc`,
see `exec_refines_amo`.) -/
structure ResvNop : Prop where
  load : ∀ (p : Arch.pa) (n : Nat) (σ : SState), load_reservation p n σ = .ok () σ
  cancel : ∀ σ : SState, cancel_reservation () σ = .ok () σ

theorem vmem_read_addr_lr (hres : ResvNop) {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64}
    {w : Nat} (aq rl : Bool) (hacc : AtomAccess σ a w lrPerm) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? (a.toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), vmem_read_addr (.Virtaddr a) w (.LoadReserved (aq, rl, .Data)) aq (aq && rl) true σ =
        .ok (.Ok v) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  have hpc := check_pma_of_pmaCheck (pmaCheck_lr aq rl hacc.aligned hacc.pma)
  obtain ⟨v, hv, hvb⟩ := mem_read_res he hm hacc.w1248 hacc.nowrap hacc.nommio _ aq rl hpc f hb
  have htr := translateAddr_eq he hm a (.LoadReserved (aq, rl, .Data)) rfl
  obtain ⟨r, hr⟩ := split_on_page_boundary_ok (σ := σ) a w hacc.w1248
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  refine ⟨v, ?_, hvb⟩
  simp [vmem_read_addr, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, translationMode,
    bits_of_virtaddr, hr, sys_misaligned_order_decreasing, aligned_vaddr hacc.aligned,
    LeanRV64D.Functions.not, translate_and_read_value, htr, hv, LeanRV64D.assert, PreSail.assert,
    hres.load, bits_of_physaddr]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb'
  have hw1 : 1 ≤ w := by rcases hacc.width with h | h <;> omega
  have e : ((8 : Int) * w - 1).toNat = 8 * w - 1 := by omega
  simp only [Sail.BitVec.updateSubrange, getLsbD_updateSubrange', BitVec.getLsbD_setWidth, e]
  rw [if_pos (by omega)]
  simp only [Nat.sub_zero, show b < 8 * w - 1 + 1 by omega, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_setWidth, e]
  simp [show b < 8 * w - 1 + 1 by omega, hb']

theorem vmem_read_lr (hres : ResvNop) {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (rs1 : Reg) {w : Nat} (aq rl : Bool) (hacc : AtomAccess σ (s.getX rs1) w lrPerm) (f : Nat → BitVec 8)
    (hb : ∀ j < w, σ.mem.get? ((s.getX rs1).toNat + j) = some (f j)) :
    ∃ v : BitVec (8 * w), vmem_read (rr rs1) (BitVec.zero 64) w (.LoadReserved (aq, rl, .Data)) aq (aq && rl) true σ =
        .ok (.Ok v) σ ∧ ∀ b < 8 * w, v.getLsbD b = (f (b / 8)).getLsbD (b % 8) := by
  have hz : s.getX rs1 + BitVec.zero 64 = s.getX rs1 := BitVec.add_zero _
  obtain ⟨v, hv, hvb⟩ := vmem_read_addr_lr hres he hm aq rl hacc f hb
  refine ⟨v, ?_, hvb⟩
  simp [vmem_read, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
    ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
    get_transformed_data_addr_eq h he hm, hz, hv]

/-- **LR execute phase.** Under `ResvNop`, Sail's `execute_LOADRES` (any `aq`/`rl`) writes the
(sign-extended) memory word to `rd` and changes nothing else. -/
theorem execute_lr (hres : ResvNop) (wd : Width) (aq rl : Bool) (rd rs1 : Reg)
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hr : RMem dom s σ) (hacc : AtomAccess σ (s.getX rs1) (wdBytes wd) lrPerm)
    (hdom : ∀ j < wdBytes wd, dom (s.getX rs1 + BitVec.ofNat 64 j)) :
    execute (.LOADRES (aq, rl, rr rs1, (wdBytes wd : Int), rr rd)) σ =
      .ok RETIRE_SUCCESS (xwrite rd (amoRd s wd (s.getX rs1)) σ) := by
  obtain ⟨v, hv, hvb⟩ := vmem_read_lr hres h he hm rs1 aq rl hacc _ (rmem_bytes hr hacc.nowrap hdom)
  have hw8 : wdBytes wd ≤ 8 := by cases wd <;> decide
  delta execute; dsimp only
  simp only [execute_LOADRES, Int.toNat_natCast, bind, EStateM.bind, LeanRV64D.assert, PreSail.assert,
    LeanRV64D.Functions.xlen_bytes, zeros]
  simp only [decide_eq_true_eq, hw8, ↓reduceIte, EStateM.pure, pure, hv]
  have hmb : MemBits s (s.getX rs1) (8 * wdBytes wd) v := fun b hb => hvb b hb
  cases wd
  · have e : v = s.read32 (s.getX rs1) := MemBits.eq hmb (MemBits.read32 s _)
    subst e
    simp only [EStateM.bind, rr, wX_bits_eq, EStateM.pure, RETIRE_SUCCESS]; rfl
  · have e : v = s.read64 (s.getX rs1) := MemBits.eq hmb (MemBits.read64 s _)
    subst e
    simp only [EStateM.bind, rr, wX_bits_eq, EStateM.pure, RETIRE_SUCCESS]
    simp only [amoRd, sign_extend, Sail.BitVec.signExtend]
    exact congrArg (fun x => EStateM.Result.ok _ (xwrite rd x σ)) (BitVec.signExtend_eq _)

theorem phys_access_check_sc {σ : SState} (hm : MemEnv σ) {a : BitVec 64} {w : Nat} (aq rl : Bool)
    (hacc : AtomAccess σ a w scPerm) :
    phys_access_check (.StoreConditional (aq, rl, .Data)) .PBMT_PMA .Machine (.Physaddr a) w true σ =
      .ok (.Ok ⟨.CannotSplit, 0⟩) σ := by
  simp [phys_access_check, bind, EStateM.bind, pmpCheck_eq hm, pmaCheck_sc aq rl hacc.aligned hacc.pma]

/-- `vmem_write_addr` for a store-conditional: if Sail's reservation oracle matches the address,
the bytes are written and the result is `true`; otherwise nothing is written and it is `false`. -/
theorem vmem_write_addr_sc {σ : SState} (he : Env σ) (hm : MemEnv σ) {a : BitVec 64} {w : Nat}
    (aq rl : Bool) (hacc : AtomAccess σ a w scPerm) (data : BitVec (8 * w)) :
    (match_reservation a = true → ∃ M,
      vmem_write_addr (.Virtaddr a) w data (.StoreConditional (aq, rl, .Data)) (aq && rl) rl true σ =
        .ok (.Ok true) { σ with mem := M } ∧ StoreMem σ a w data w M) ∧
    (match_reservation a = false →
      vmem_write_addr (.Virtaddr a) w data (.StoreConditional (aq, rl, .Data)) (aq && rl) rl true σ =
        .ok (.Ok false) σ) := by
  have hpc := check_pma_of_pmaCheck (pmaCheck_sc aq rl hacc.aligned hacc.pma)
  have hea := mem_write_ea_con he hm hacc.w1248 (.StoreConditional (aq, rl, .Data)) aq rl hpc
  have htr := translateAddr_eq he hm a (.StoreConditional (aq, rl, .Data)) rfl
  have hpa := phys_access_check_sc hm aq rl hacc
  obtain ⟨r, hr⟩ := split_on_page_boundary_ok (σ := σ) a w hacc.w1248
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  obtain ⟨M, hM, hst⟩ := mem_write_value_con he hm hacc.raw (.StoreConditional (aq, rl, .Data)) aq rl hpc data
  have hw1 : 1 ≤ w := by rcases hacc.width with h | h <;> omega
  constructor
  · intro hmr
    refine ⟨M, ?_, hst⟩
    simp [vmem_write_addr, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, translationMode,
      bits_of_virtaddr, hr, sys_misaligned_order_decreasing, aligned_vaddr hacc.aligned,
      LeanRV64D.Functions.not, htr, hea, LeanRV64D.assert, PreSail.assert, is_store_conditional,
      bits_of_physaddr, hmr]
    rw [extract_full hw1]
    simp [hM, EStateM.pure, EStateM.bind, ExceptT.bindCont]
  · intro hmr
    simp [vmem_write_addr, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, translationMode,
      bits_of_virtaddr, hr, sys_misaligned_order_decreasing, aligned_vaddr hacc.aligned,
      LeanRV64D.Functions.not, htr, LeanRV64D.assert, PreSail.assert, is_store_conditional,
      bits_of_physaddr, hmr, hpa]

/-- The memory map after a store-conditional that succeeded (`b = true`) or failed (`b = false`). -/
def ScMem (σ : SState) (a : BitVec 64) (w : Nat) (v : BitVec 64) (b : Bool)
    (M : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ n, M.get? n = if b ∧ a.toNat ≤ n ∧ n < a.toNat + w then some (v.extractLsb' (8 * (n - a.toNat)) 8)
    else σ.mem.get? n

/-- **SC execute phase.** Under `ResvNop`, Sail's `execute_STORECON` (any `aq`/`rl`), with its
reservation oracle answering `b` for the address: if `b`, the low bytes of `rs2` are stored and `rd`
gets `0`; otherwise memory is unchanged and `rd` gets `1`. -/
theorem execute_sc (hres : ResvNop) (wd : Width) (aq rl : Bool) (rd rs1 rs2 : Reg) {s : State}
    {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hacc : AtomAccess σ (s.getX rs1) (wdBytes wd) scPerm) (b : Bool)
    (hb : match_reservation (s.getX rs1) = b) :
    ∃ M, execute (.STORECON (aq, rl, rr rs2, rr rs1, (wdBytes wd : Int), rr rd)) σ =
        .ok RETIRE_SUCCESS (xwrite rd (if b then 0 else 1) { σ with mem := M }) ∧
      ScMem σ (s.getX rs1) (wdBytes wd) (s.getX rs2) b M := by
  have hw8 : wdBytes wd ≤ 8 := by cases wd <;> decide
  have hw1 : 1 ≤ wdBytes wd := by cases wd <;> decide
  have hz : s.getX rs1 + BitVec.zero 64 = s.getX rs1 := BitVec.add_zero _
  let data : BitVec (8 * wdBytes wd) := BitVec.setWidth (8 * wdBytes wd)
    (Sail.BitVec.extractLsb (s.getX rs2) (↑(wdBytes wd) * 8 - 1 : Int).toNat 0)
  have hbytes : ∀ j < wdBytes wd, data.extractLsb' (8 * j) 8 = (s.getX rs2).extractLsb' (8 * j) 8 := by
    intro j hj
    have e : ((wdBytes wd : Int) * 8 - 1).toNat = 8 * wdBytes wd - 1 := by omega
    apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp only [data, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Sail.BitVec.extractLsb,
      BitVec.getLsbD_extractLsb, e]
    simp [ht, show 8 * j + t < 8 * wdBytes wd by omega, show 8 * j + t < 8 * wdBytes wd - 1 + 1 by omega,
      show 8 * j + t ≤ 8 * wdBytes wd - 1 by omega]
  have hvw := vmem_write_addr_sc he hm aq rl hacc data
  obtain ⟨M, hvM, hMs⟩ : ∃ M, vmem_write (rr rs1) (BitVec.zero 64) (wdBytes wd) data
      (.StoreConditional (aq, rl, .Data)) (aq && rl) rl true σ = .ok (.Ok b) { σ with mem := M } ∧
      ScMem σ (s.getX rs1) (wdBytes wd) (s.getX rs2) b M := by
    have hvm : ∀ r σ', vmem_write_addr (.Virtaddr (s.getX rs1)) (wdBytes wd) data
        (.StoreConditional (aq, rl, .Data)) (aq && rl) rl true σ = .ok r σ' →
        vmem_write (rr rs1) (BitVec.zero 64) (wdBytes wd) data
          (.StoreConditional (aq, rl, .Data)) (aq && rl) rl true σ = .ok r σ' := by
      intro r σ' hx
      simp [vmem_write, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
        MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
        ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
        get_transformed_data_addr_eq h he hm, hz, hx]
    cases b
    · refine ⟨σ.mem, hvm _ _ (hvw.2 hb), fun n => ?_⟩
      simp
    · obtain ⟨M, hM, hst⟩ := hvw.1 hb
      refine ⟨M, hvm _ _ hM, fun n => ?_⟩
      rw [hst n]
      by_cases c : (s.getX rs1).toNat ≤ n ∧ n < (s.getX rs1).toNat + wdBytes wd
      · rw [if_pos c, if_pos ⟨rfl, c⟩, hbytes _ (by omega)]
      · rw [if_neg c, if_neg (by simp [c])]
  refine ⟨M, ?_, hMs⟩
  delta execute; dsimp only
  simp only [execute_STORECON, Int.toNat_natCast, bind, EStateM.bind, LeanRV64D.assert, PreSail.assert,
    LeanRV64D.Functions.xlen_bytes, zeros, decide_eq_true_eq, hw8, ↓reduceIte, EStateM.pure, pure,
    h.rX]
  simp only [data] at hvM
  simp only [hvM, rr, wX_bits_eq, hres.cancel, EStateM.pure, RETIRE_SUCCESS]
  cases b <;>
  · simp only [EStateM.bind, wX_bits_eq, hres.cancel, EStateM.pure, Bool.not_false, Bool.not_true,
      bool_bit_forwards]
    rfl

/-! ## Instruction-level refinement for the A extension -/

/-- An atomic access region: everything in `AtomAccess` except alignment (which follows from the
user model's own alignment check succeeding). -/
structure AtomRegion (σ : SState) (a : BitVec 64) (w : Nat) (perm : PMA → Bool) : Prop where
  nowrap : a.toNat + w < 2 ^ 64
  pma : PmaAllows σ a w perm
  nommio : NoMMIO σ a w

theorem AtomRegion.frame {σ σ' : SState} {a : BitVec 64} {w : Nat} {perm : PMA → Bool}
    (h : AtomRegion σ a w perm) (hf : SameCfg σ σ') : AtomRegion σ' a w perm where
  nowrap := h.nowrap
  pma := by unfold PmaAllows; rw [hf _ rfl (by decide) (by decide)]; exact h.pma
  nommio := by
    obtain ⟨h1, h2, hb, hb1, hb2⟩ := h.nommio
    exact ⟨h1, h2, hb, by rw [hf _ rfl (by decide) (by decide)]; exact hb1, hb2⟩

theorem AtomRegion.access {σ : SState} {a : BitVec 64} {wd : Width} {perm : PMA → Bool}
    (h : AtomRegion σ a (wdBytes wd) perm) (hal : a.toNat % wdBytes wd = 0) :
    AtomAccess σ a (wdBytes wd) perm :=
  ⟨by cases wd <;> simp [wdBytes], hal, h.nowrap, h.pma, h.nommio⟩

/-- The Sail instruction for a user-model AMO / `lr` / `sc`, with the given `aq`/`rl` bits (the user
model ignores them); `none` for every other instruction. -/
noncomputable def toSailAmo (aq rl : Bool) : Instr → Option instruction
  | .amo op wd rd rs1 rs2 => some (.AMO (amoToSail op, aq, rl, rr rs2, rr rs1, (wdBytes wd : Int), rr rd))
  | .lr wd rd rs1 => some (.LOADRES (aq, rl, rr rs1, (wdBytes wd : Int), rr rd))
  | .sc wd rd rs1 rs2 => some (.STORECON (aq, rl, rr rs2, rr rs1, (wdBytes wd : Int), rr rd))
  | _ => none

/-- What an atomic instruction needs of the Sail state: the (naturally aligned) access is permitted
by the PMA for that kind of atomic and is plain, non-wrapping RAM; AMOs and `lr` read only bytes
covered by `RMem dom`; and for `sc`, Sail's reservation oracle `match_reservation` agrees with the
user model's reservation register on the address. -/
def AmoOk (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Instr → Prop
  | .amo op wd _ rs1 _ =>
    AtomRegion σ (s.getX rs1) (wdBytes wd) (amoPerm (amoToSail op) (wdBytes wd)) ∧
      ∀ j < wdBytes wd, dom (s.getX rs1 + BitVec.ofNat 64 j)
  | .lr wd _ rs1 =>
    AtomRegion σ (s.getX rs1) (wdBytes wd) lrPerm ∧ ∀ j < wdBytes wd, dom (s.getX rs1 + BitVec.ofNat 64 j)
  | .sc wd _ rs1 _ =>
    AtomRegion σ (s.getX rs1) (wdBytes wd) scPerm ∧
      match_reservation (s.getX rs1) = (s.reservation == some (s.getX rs1))
  | _ => True

theorem R.withMem {s : State} {σ : SState} (h : R s σ) (M : Std.ExtHashMap Nat (BitVec 8)) :
    R s { σ with mem := M } := ⟨h.x, h.pc⟩

theorem SameCfg.withMem (σ : SState) (M : Std.ExtHashMap Nat (BitVec 8)) :
    SameCfg σ { σ with mem := M } := fun _ _ _ _ => rfl

theorem setX_mem (s : State) (r : BitVec 5) (v : BitVec 64) : (s.setX r v).mem = s.mem := by
  simp only [State.setX]; split <;> rfl

theorem setX_pc (s : State) (r : BitVec 5) (v : BitVec 64) : (s.setX r v).pc = s.pc := by
  simp only [State.setX]; split <;> rfl

theorem R.of_regs {s t : State} {σ : SState} (h : R s σ) (hx : t.x = s.x) (hpc : t.pc = s.pc) :
    R t σ where
  x r := by
    have : t.getX r = s.getX r := by unfold State.getX; rw [hx]
    rw [this]; exact h.x r
  pc := by rw [hpc]; exact h.pc

theorem amoMem_regs (s : State) (op : AmoOp) (wd : Width) (a v : BitVec 64) :
    (amoMem s op wd a v).x = s.x ∧ (amoMem s op wd a v).pc = s.pc := by
  cases wd <;> simp [amoMem, State.write64, State.write32, State.write16, State.write8]

theorem write_regs (s : State) (a v : BitVec 64) :
    (s.write32 a (v.extractLsb' 0 32)).x = s.x ∧ (s.write32 a (v.extractLsb' 0 32)).pc = s.pc ∧
    (s.write64 a v).x = s.x ∧ (s.write64 a v).pc = s.pc := by
  simp [State.write64, State.write32, State.write16, State.write8]

theorem exec_align {n : Nat} {a : BitVec 64} {s' k : State}
    (hs : (if a.toNat % n != 0 then (throw Exit.misalignedAtomic : Result) else pure k) = .ok s') :
    a.toNat % n = 0 ∧ s' = k := by
  by_cases c : a.toNat % n = 0
  · simp only [c, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at hs
    exact ⟨c, hs.symm⟩
  · simp [c, throw, throwThe, MonadExceptOf.throw, Except.instMonad] at hs

/-- The user-model state after `sc` (before advancing the pc). -/
def scS1 (s : State) (wd : Width) (rs1 rs2 : Reg) (ok : Bool) : State :=
  if ok then
    (match wd with
      | .w => s.write32 (s.getX rs1) ((s.getX rs2).extractLsb' 0 32)
      | .d => s.write64 (s.getX rs1) (s.getX rs2))
  else s

def scState (s : State) (wd : Width) (rd rs1 rs2 : Reg) : State :=
  let ok := s.reservation == some (s.getX rs1)
  { (scS1 s wd rs1 rs2 ok).setX rd (if ok then 0 else 1) with reservation := none }

theorem exec_amo_eq {op : AmoOp} {wd : Width} {rd rs1 rs2 : Reg} {len : BitVec 64} {s s' : State}
    (hs : exec (.amo op wd rd rs1 rs2) len s = .ok s') :
    (s.getX rs1).toNat % wdBytes wd = 0 ∧
      s' = ((amoMem s op wd (s.getX rs1) (s.getX rs2)).setX rd (amoRd s wd (s.getX rs1))).next len := by
  simp only [exec] at hs
  cases wd <;> exact exec_align hs

theorem exec_lr_eq {wd : Width} {rd rs1 : Reg} {len : BitVec 64} {s s' : State}
    (hs : exec (.lr wd rd rs1) len s = .ok s') :
    (s.getX rs1).toNat % wdBytes wd = 0 ∧
      s' = ({ s.setX rd (amoRd s wd (s.getX rs1)) with reservation := some (s.getX rs1) } : State).next len := by
  simp only [exec] at hs
  cases wd <;> exact exec_align hs

theorem exec_sc_eq {wd : Width} {rd rs1 rs2 : Reg} {len : BitVec 64} {s s' : State}
    (hs : exec (.sc wd rd rs1 rs2) len s = .ok s') :
    (s.getX rs1).toNat % wdBytes wd = 0 ∧ s' = (scState s wd rd rs1 rs2).next len := by
  simp only [exec] at hs
  cases wd <;> exact exec_align hs

/-- **Refinement of the A extension.** Every user-model AMO (all nine operations, `.w` and `.d`),
`lr` and `sc` is refined by Sail's `execute_AMO` / `execute_LOADRES` / `execute_STORECON`, for any
`aq`/`rl` bits: started in related states, Sail retires, the resulting states are related, the
environment invariants are preserved and Sail memory still agrees with user memory on `dom`.

Conditional on `ResvNop` (Sail's reservation primitives are opaque axioms) and, for `sc`, on Sail's
`match_reservation` oracle agreeing with the user model's reservation (part of `AmoOk`). -/
theorem exec_refines_amo (hres : ResvNop) (aq rl : Bool) {i : Instr} {ins : instruction}
    (hi : toSailAmo aq rl i = some ins) (len : Int) {dom : BitVec 64 → Prop} {s s' : State} {σ : SState}
    (h : R s σ) (he : Env σ) (hm : MemEnv σ) (hr : RMem dom s σ) (hok : AmoOk dom s σ i)
    (hs : exec i (BitVec.ofInt 64 len) s = .ok s') :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ Env σ' ∧ MemEnv σ' ∧
      RMem dom s' σ' ∧ SameCfg σ σ' ∧ sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  cases i <;> simp only [toSailAmo, reduceCtorEq, Option.some.injEq] at hi <;> subst hi
  case amo op wd rd rs1 rs2 =>
    obtain ⟨hreg, hdom⟩ := hok
    obtain ⟨hal, rfl⟩ := exec_amo_eq hs
    let t := (amoMem s op wd (s.getX rs1) (s.getX rs2)).setX rd (amoRd s wd (s.getX rs1))
    have htpc : t.pc = s.pc := by simp only [t, setX_pc]; exact (amoMem_regs ..).2
    have hRt : ∀ σ2 : SState, R s σ2 → R t (xwrite rd (amoRd s wd (s.getX rs1)) σ2) := by
      intro σ2 h2
      exact (h2.of_regs (amoMem_regs ..).1 (amoMem_regs ..).2).setX rd _
    obtain ⟨σ', hx, hR, hc, hP, h1⟩ := sailExecute_gen (t := t) h htpc
      (fun M => ∀ x, dom x → M.get? x.toNat = some (t.mem x)) (fun σ1 h1 hc1 hmem1 hn1 => by
        obtain ⟨M, hM, hst⟩ := execute_amo op wd aq rl rd rs1 rs2 h1 (he.frame hc1) (hm.frame hc1)
          (fun x hx => by rw [hmem1]; exact hr x hx) ((hreg.frame hc1).access hal) hdom
        refine ⟨_, hM, hRt _ (h1.withMem M), (SameCfg.withMem σ1 M).trans (SameCfg.xwrite _ _ _),
          by rw [xwrite_get_nextPC]; exact hn1, ?_⟩
        intro x hx; rw [xwrite_mem]; simp only [t, setX_mem]; exact hst x hx)
    exact ⟨σ', hx, hR, he.frame hc, hm.frame hc, hP, hc, h1⟩
  case lr wd rd rs1 =>
    obtain ⟨hreg, hdom⟩ := hok
    obtain ⟨hal, rfl⟩ := exec_lr_eq hs
    let t : State := { s.setX rd (amoRd s wd (s.getX rs1)) with reservation := some (s.getX rs1) }
    have htpc : t.pc = s.pc := setX_pc s rd _
    obtain ⟨σ', hx, hR, hc, hP, h1⟩ := sailExecute_gen (t := t) h htpc
      (fun M => ∀ x, dom x → M.get? x.toNat = some (t.mem x)) (fun σ1 h1 hc1 hmem1 hn1 => by
        have hx1 := execute_lr hres wd aq rl rd rs1 h1 (he.frame hc1) (hm.frame hc1)
          (fun x hx => by rw [hmem1]; exact hr x hx) ((hreg.frame hc1).access hal) hdom
        have hR1 := h1.setX rd (amoRd s wd (s.getX rs1))
        refine ⟨_, hx1, ⟨hR1.x, hR1.pc⟩, SameCfg.xwrite _ _ _, by rw [xwrite_get_nextPC]; exact hn1, ?_⟩
        intro x hx; rw [xwrite_mem, hmem1]; simp only [t, setX_mem]; exact hr x hx)
    exact ⟨σ', hx, hR, he.frame hc, hm.frame hc, hP, hc, h1⟩
  case sc wd rd rs1 rs2 =>
    obtain ⟨hreg, hmr⟩ := hok
    obtain ⟨hal, rfl⟩ := exec_sc_eq hs
    let ok := s.reservation == some (s.getX rs1)
    let s1 : State := scS1 s wd rs1 rs2 ok
    let t : State := scState s wd rd rs1 rs2
    have hs1r : s1.x = s.x ∧ s1.pc = s.pc := by
      simp only [s1, scS1]; split
      · cases wd
        · exact ⟨(write_regs ..).1, (write_regs ..).2.1⟩
        · exact ⟨(write_regs s _ (s.getX rs2)).2.2.1, (write_regs s _ (s.getX rs2)).2.2.2⟩
      · exact ⟨rfl, rfl⟩
    have htpc : t.pc = s.pc := by simp only [t, scState, setX_pc]; exact hs1r.2
    have htm : t.mem = s1.mem := by simp only [t, scState, setX_mem]; rfl
    have hws : ok = true → WS s s1 (s.getX rs1) (wdBytes wd) (s.getX rs2) := by
      intro hok'
      simp only [s1, scS1, hok', if_true]
      cases wd
      · exact WS.trunc (by decide) (WS.write32 _ _ _)
      · exact WS.write64 _ _ _
    have hs1e : ok = false → s1 = s := by intro hok'; simp only [s1, scS1, hok']; rfl
    obtain ⟨σ', hx, hR, hc, hP, h1⟩ := sailExecute_gen (t := t) h htpc
      (fun M => ∀ x, dom x → M.get? x.toNat = some (t.mem x)) (fun σ1 h1 hc1 hmem1 hn1 => by
        obtain ⟨M, hM, hst⟩ := execute_sc hres wd aq rl rd rs1 rs2 h1 (he.frame hc1) (hm.frame hc1)
          ((hreg.frame hc1).access hal) ok hmr
        have hR1 : R s1 { σ1 with mem := M } := (h1.withMem M).of_regs hs1r.1 hs1r.2
        have hR2 := hR1.setX rd (if ok then 0 else 1)
        refine ⟨_, hM, ⟨hR2.x, hR2.pc⟩, (SameCfg.withMem σ1 M).trans (SameCfg.xwrite _ _ _),
          by rw [xwrite_get_nextPC]; exact hn1, ?_⟩
        intro x hx
        rw [xwrite_mem]; show M.get? x.toNat = some (t.mem x); rw [htm]
        cases hok' : ok
        · rw [hs1e hok']
          have := hst x.toNat
          simp only [hok', Bool.false_eq_true, false_and, if_false] at this
          show M.get? x.toNat = _
          rw [this, hmem1]; exact hr x hx
        · refine rmem_store_gen hr hreg.nowrap (M := M) (fun n => ?_) (hws hok') x hx
          have := hst n
          simp only [hok', true_and] at this
          rw [this, hmem1])
    exact ⟨σ', hx, hR, he.frame hc, hm.frame hc, hP, hc, h1⟩

end RV64.User.SailRefine
