import RISCV.UserSail.System
import RISCV.UserSail.Amo

/-!
# Sail's decoder agrees with the user model's decoder

* `DecEnv σ`: the Sail configuration the refinement assumes for decoding — machine mode, `misa` with
  A, M, F, D, C, B set, `mstatus.FS ≠ Off`, landing pads off (`mseccfg.MLPE = 0`).
* `ce_eq`: under `DecRegs` (the registers `currentlyEnabled` reads are present) every
  `currentlyEnabled ext` succeeds without changing the state; its value is `ceB σ ext`, and
  `DecEnv.ce_*` pin down that value for every extension whose value does not depend on
  unconstrained configuration (S, U, V, vector sub-extensions, `Zibi`, `Zvabd` remain open).
* `sail_eval`: a symbolic evaluator that proves `P σ = .ok v σ` for a Sail program `P` that only
  reads state through `currentlyEnabled` (the decoders `ext_decode`/`ext_decode_compressed` on a
  concrete word), by head reduction and peeling `bind`s, deciding branch conditions with the
  `ceB` facts.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

structure DecRegs (σ : SState) : Prop where
  priv : σ.regs.get? cur_privilege = some Privilege.Machine
  misa : ∃ m, σ.regs.get? misa = some m
  mstatus : ∃ m, σ.regs.get? mstatus = some m
  mseccfg : ∃ c, σ.regs.get? mseccfg = some c

noncomputable def ceB (σ : SState) (e : extension) : Bool :=
  match currentlyEnabled e σ with
  | .ok b _ => b
  | .error _ _ => false

theorem ceB_of {σ : SState} {e : extension} {b : Bool} (h : currentlyEnabled e σ = .ok b σ) :
    currentlyEnabled e σ = .ok (ceB σ e) σ := by
  simp [ceB, h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ce_ok {σ : SState} (hd : DecRegs σ) :
    ∀ n, ∀ e, (currentlyEnabled_measure e).toNat = n → currentlyEnabled e σ = .ok (ceB σ e) σ := by
  obtain ⟨m, hm⟩ := hd.misa
  obtain ⟨ms, hms⟩ := hd.mstatus
  obtain ⟨c, hc⟩ := hd.mseccfg
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro e hn
  have ih' : ∀ e', (currentlyEnabled_measure e').toNat < n → currentlyEnabled e' σ = .ok (ceB σ e') σ :=
    fun e' h => ih _ h e' rfl
  suffices hx : ∃ b, currentlyEnabled e σ = .ok b σ by
    obtain ⟨b, hb⟩ := hx; exact ceB_of hb
  rw [currentlyEnabled.eq_def]
  cases e <;> simp only [currentlyEnabled_measure] at hn <;> subst hn <;>
    simp (disch := decide) [bind, EStateM.bind, pure, EStateM.pure, readReg_of_get hm, readReg_of_get hms,
      readReg_of_get hc, readReg_of_get hd.priv, ih', get_xLPE,
      is_zfinx_enabled_by_stateen, check_stateen_bit, virtual_memory_supported]

theorem ce_eq {σ : SState} (hd : DecRegs σ) (e : extension) :
    currentlyEnabled e σ = .ok (ceB σ e) σ := ce_ok hd _ e rfl

theorem bind_ok {α β} {A : SailM α} {k : α → SailM β} {σ : SState} {x : α}
    (h : A σ = .ok x σ) : (A >>= k) σ = k x σ := by
  simp [bind, EStateM.bind, h]

theorem pure_ok {α} {v x : α} (σ : SState) (h : v = x) : (pure v : SailM α) σ = .ok x σ := by
  subst h; rfl

theorem and_eval_l {x y : Bool} (h : x = false) : (x && y) = false := by simp [h]
theorem and_eval_r {x y : Bool} (h : y = false) : (x && y) = false := by simp [h]
theorem and_eval_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by simp [hx, hy]
theorem or_eval_l {x y : Bool} (h : x = true) : (x || y) = true := by simp [h]
theorem or_eval_r {x y : Bool} (h : y = true) : (x || y) = true := by simp [h]
theorem or_eval_ff {x y : Bool} (hx : x = false) (hy : y = false) : (x || y) = false := by simp [hx, hy]
theorem not_eval_t {x : Bool} (h : x = true) : (!x) = false := by simp [h]
theorem not_eval_f {x : Bool} (h : x = false) : (!x) = true := by simp [h]
theorem ne_true_of_false {x : Bool} (h : x = false) : ¬ x = true := by simp [h]
theorem ceB_eq_of {σ : SState} {e : extension} {b : Bool} {σ' : SState}
    (h : currentlyEnabled e σ = .ok b σ') : ceB σ e = b := by simp [ceB, h]


structure DecEnv (σ : SState) : Prop where
  priv : σ.regs.get? cur_privilege = some Privilege.Machine
  misa : ∃ m, σ.regs.get? misa = some m ∧ _get_Misa_A m = 1#1 ∧ _get_Misa_M m = 1#1 ∧
    _get_Misa_F m = 1#1 ∧ _get_Misa_D m = 1#1 ∧ _get_Misa_C m = 1#1 ∧ _get_Misa_B m = 1#1
  mstatus : ∃ ms, σ.regs.get? mstatus = some ms ∧ _get_Mstatus_FS ms ≠ 0#2
  seccfg : ∃ c, σ.regs.get? mseccfg = some c ∧ _get_Seccfg_MLPE c = 0#1

theorem DecEnv.regs {σ : SState} (h : DecEnv σ) : DecRegs σ where
  priv := h.priv
  misa := let ⟨m, hm, _⟩ := h.misa; ⟨m, hm⟩
  mstatus := let ⟨m, hm, _⟩ := h.mstatus; ⟨m, hm⟩
  mseccfg := let ⟨c, hc, _⟩ := h.seccfg; ⟨c, hc⟩

theorem DecEnv.env {σ : SState} (h : DecEnv σ) : Env σ where
  priv := h.priv
  misa := let ⟨m, hm, _, _, _, _, hC, _⟩ := h.misa; ⟨m, hm, hC⟩
  seccfg := h.seccfg

/-- `DecEnv` only depends on `cur_privilege`, `misa`, `mseccfg` and `mstatus.FS ≠ Off`. -/
theorem DecEnv.frame {σ σ' : SState} (h : DecEnv σ)
    (hp : σ'.regs.get? Register.cur_privilege = σ.regs.get? Register.cur_privilege)
    (hm : σ'.regs.get? Register.misa = σ.regs.get? Register.misa)
    (hc : σ'.regs.get? Register.mseccfg = σ.regs.get? Register.mseccfg)
    (hs : ∀ ms, σ.regs.get? Register.mstatus = some ms → _get_Mstatus_FS ms ≠ 0#2 →
      ∃ ms', σ'.regs.get? Register.mstatus = some ms' ∧ _get_Mstatus_FS ms' ≠ 0#2) : DecEnv σ' where
  priv := hp ▸ h.priv
  misa := hm ▸ h.misa
  seccfg := hc ▸ h.seccfg
  mstatus := let ⟨ms, h1, h2⟩ := h.mstatus; hs ms h1 h2

theorem DecEnv.sameCfg {σ σ' : SState} (h : DecEnv σ) (hf : SameCfg σ σ') : DecEnv σ' :=
  h.frame (hf _ rfl (by decide) (by decide)) (hf _ rfl (by decide) (by decide))
    (hf _ rfl (by decide) (by decide))
    (fun ms h1 h2 => ⟨ms, by rw [hf _ rfl (by decide) (by decide)]; exact h1, h2⟩)

theorem ceB_eq_of' {σ : SState} {e : extension} {b : Bool}
    (h : currentlyEnabled e σ = .ok b σ) : ceB σ e = b := ceB_eq_of h

set_option linter.unusedSimpArgs false

/-- Prove `ceB σ ext = b` from `DecEnv σ` by unfolding `currentlyEnabled`. -/
macro "ce_fact" h:ident : tactic => `(tactic| (
  obtain ⟨m, hm, hA, hM, hF, hD, hC, hB⟩ := ($h).misa
  obtain ⟨ms, hms, hFS⟩ := ($h).mstatus
  obtain ⟨c, hc, hL⟩ := ($h).seccfg
  apply ceB_eq_of'
  simp [currentlyEnabled, hartSupports, bind, EStateM.bind, pure, EStateM.pure, readReg_of_get hm,
    readReg_of_get hms, readReg_of_get hc, readReg_of_get ($h).priv, hA, hM, hF, hD, hC, hB, hFS, hL,
    get_xLPE, is_zfinx_enabled_by_stateen, check_stateen_bit, virtual_memory_supported,
    bool_bit_backwards, LeanRV64D.Defs.xlen, LeanRV64D.Functions.xlen, LeanRV64D.Defs.flen,
    LeanRV64D.Functions.flen, LeanRV64D.Functions.not, vector_support_ge, vector_support_level,
    plat_reservation_set_size_exp]))

theorem DecEnv.ce_Ext_M {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_M = true := by
  ce_fact h
theorem DecEnv.ce_Ext_A {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_A = true := by
  ce_fact h
theorem DecEnv.ce_Ext_F {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_F = true := by
  ce_fact h
theorem DecEnv.ce_Ext_D {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_D = true := by
  ce_fact h
theorem DecEnv.ce_Ext_B {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_B = true := by
  ce_fact h
theorem DecEnv.ce_Ext_H {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_H = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zic64b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zic64b = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicbom {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicbom = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicbop {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicbop = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicboz {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicboz = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicfilp {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicfilp = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicfiss {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicfiss = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicntr {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicntr = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicond {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicond = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicsr {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicsr = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zifencei {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zifencei = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zihintntl {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zihintntl = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zihintpause {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zihintpause = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zihpm {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zihpm = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zimop {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zimop = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zmmul {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zmmul = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zaamo {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zaamo = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zabha {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zabha = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zacas {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zacas = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zalrsc {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zalrsc = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zama16b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zama16b = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zawrs {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zawrs = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Za64rs {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Za64rs = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Za128rs {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Za128rs = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zfa {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zfa = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zfbfmin {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zfbfmin = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zfh {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zfh = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zfhmin {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zfhmin = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zfinx {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zfinx = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zdinx {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zdinx = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zca {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zca = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zcb {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zcb = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zcd {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zcd = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zcf {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zcf = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zcmop {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zcmop = true := by
  ce_fact h
theorem DecEnv.ce_Ext_C {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_C = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zba {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zba = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zbb {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zbb = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zbc {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zbc = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zbkb {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zbkb = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zbkc {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zbkc = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zbkx {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zbkx = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zbs {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zbs = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Ziccamoa {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Ziccamoa = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Ziccamoc {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Ziccamoc = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Ziccif {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Ziccif = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zicclsm {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zicclsm = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Ziccrse {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Ziccrse = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zknd {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zknd = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zkne {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zkne = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zknh {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zknh = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zkr {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zkr = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zksed {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zksed = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zksh {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zksh = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zkt {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zkt = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zhinx {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zhinx = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zhinxmin {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zhinxmin = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvl32b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvl32b = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvl64b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvl64b = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvl128b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvl128b = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvl256b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvl256b = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvl512b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvl512b = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvl1024b {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvl1024b = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvkt {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvkt = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvkn {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvkn = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvknc {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvknc = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvkng {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvkng = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvks {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvks = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvksc {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvksc = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Zvksg {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Zvksg = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Sscofpmf {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Sscofpmf = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Ssstateen {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Ssstateen = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Sstc {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Sstc = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Sv32 {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Sv32 = false := by
  ce_fact h
theorem DecEnv.ce_Ext_Svade {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Svade = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Svadu {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Svadu = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Svinval {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Svinval = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Smcntrpmf {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Smcntrpmf = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Smmpm {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Smmpm = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Smnpm {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Smnpm = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Smstateen {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Smstateen = true := by
  ce_fact h
theorem DecEnv.ce_Ext_Ssqosid {σ : SState} (h : DecEnv σ) : ceB σ extension.Ext_Ssqosid = true := by
  ce_fact h

open Lean Meta Elab Tactic

/-- Evaluate a Boolean expression to a literal, using `facts : ceB σ e = b` for the opaque
`currentlyEnabled` results. Returns the literal and a proof `b = lit`. -/
partial def evalBool (facts : Array Expr) (b : Expr) : MetaM (Option (Bool × Expr)) := do
  let b ← instantiateMVars b
  let b := b.consumeMData
  let fn := b.getAppFn
  let args := b.getAppArgs
  if fn.isConstOf ``Bool.and && args.size == 2 then
    let x := args[0]!; let y := args[1]!
    if let some (false, py) ← evalBool facts y then
      return some (false, mkApp3 (mkConst ``and_eval_r) x y py)
    if let some (bx, px) ← evalBool facts x then
      if !bx then return some (false, mkApp3 (mkConst ``and_eval_l) x y px)
      if let some (true, py) ← evalBool facts y then
        return some (true, mkApp4 (mkConst ``and_eval_tt) x y px py)
    return none
  if fn.isConstOf ``Bool.or && args.size == 2 then
    let x := args[0]!; let y := args[1]!
    if let some (true, py) ← evalBool facts y then
      return some (true, mkApp3 (mkConst ``or_eval_r) x y py)
    if let some (bx, px) ← evalBool facts x then
      if bx then return some (true, mkApp3 (mkConst ``or_eval_l) x y px)
      if let some (false, py) ← evalBool facts y then
        return some (false, mkApp4 (mkConst ``or_eval_ff) x y px py)
    return none
  if fn.isConstOf ``Bool.not && args.size == 1 then
    let x := args[0]!
    if let some (bx, px) ← evalBool facts x then
      return some (!bx, mkApp2 (mkConst (if bx then ``not_eval_t else ``not_eval_f)) x px)
    return none
  if fn.isConstOf ``ceB then
    for f in facts do
      let some (_, l, r) := (← instantiateMVars (← inferType f)).eq? | continue
      if ← isDefEq l b then
        let r ← whnfD r
        if r.isConstOf ``Bool.true then return some (true, f)
        if r.isConstOf ``Bool.false then return some (false, f)
    return none
  let b' ← whnfD b
  if b'.isConstOf ``Bool.true then
    return some (true, ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b (mkConst ``Bool.true)))
  if b'.isConstOf ``Bool.false then
    return some (false, ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b (mkConst ``Bool.false)))
  return none

/-- Head-reduce a monadic program: beta, zeta, `letFun`, matchers on constructors, `ite`/`dite`
with a decidable instance that evaluates, and projections. Never unfolds `bind` or
`currentlyEnabled`. -/
partial def sailHead (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  match e.getAppFn with
  | .const n _ =>
    if n == ``Bind.bind || n == ``Pure.pure || n == ``currentlyEnabled then return e
    if n == ``ite || n == ``dite then
      let args := e.getAppArgs
      -- ite {α} c [inst] t e
      let inst ← whnfD args[2]!
      match inst.getAppFn with
      | .const ``Decidable.isTrue _ =>
        let t := args[3]!
        return ← sailHead (if n == ``ite then mkAppN t args[5:] else mkAppN (.app t inst.appArg!) args[5:])
      | .const ``Decidable.isFalse _ =>
        let f := args[4]!
        return ← sailHead (if n == ``ite then mkAppN f args[5:] else mkAppN (.app f inst.appArg!) args[5:])
      | _ => return e
    if let ReduceMatcherResult.reduced e' ← reduceMatcher? e then return ← sailHead e'
    -- delta-unfold other definitions (SailM helpers, `Functor.map`, instances)
    if let some e' ← unfoldDefinition? e then return ← sailHead e'
    return e
  | _ => return e

def assignChecked (g : MVarId) (pf : Expr) : MetaM Bool := do
  if ← isDefEq (← g.getType) (← inferType pf) then
    g.assign pf; return true
  return false

/-- Prove `P σ = rhs` for a Sail program `P` by symbolic evaluation. -/
partial def sailEval (ce : Expr) (facts : Array Expr) (g : MVarId) : MetaM Unit := do
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := t.eq? | throwError "sail_eval: not an equation{indentExpr t}"
  let .app P σ := lhs | throwError "sail_eval: lhs not an application{indentExpr lhs}"
  let P ← sailHead P
  let fn := P.getAppFn
  let args := P.getAppArgs
  if fn.isConstOf ``Bind.bind && args.size == 6 then
    let A := args[4]!; let k := args[5]!
    let α := args[2]!
    let x ← mkFreshExprMVar α
    let resTy ← whnfD (← inferType (.app A σ))
    let okx := mkAppN (mkConst ``EStateM.Result.ok resTy.getAppFn.constLevels!) (resTy.getAppArgs ++ #[x, σ])
    let hA ← mkFreshExprMVar (← mkEq (.app A σ) okx)
    sailEval ce facts hA.mvarId!
    let x ← instantiateMVars x
    let rest ← mkFreshExprMVar (← mkEq (.app (.app k x) σ) rhs)
    let pf ← mkEqTrans (mkAppN (mkConst ``bind_ok) #[α, args[3]!, A, k, σ, x, hA]) rest
    unless ← assignChecked g pf do throwError "sail_eval: bind step failed"
    sailEval ce facts rest.mvarId!
  else if fn.isConstOf ``Pure.pure && args.size == 4 then
    let v := args[3]!
    -- evaluate the head of `v` to a constructor if possible
    let v' ← whnfD v
    let v' := if v'.getAppFn.isConst && (← isConstructorApp v') then v' else v
    let pf ← mkAppM ``pure_ok #[σ, ← mkEqRefl v']
    unless ← assignChecked g pf do
      throwError "sail_eval: result mismatch{indentExpr v'}\nexpected{indentExpr rhs}"
  else if fn.isConstOf ``currentlyEnabled then
    let pf := mkApp ce args[0]!
    unless ← assignChecked g pf do throwError "sail_eval: currentlyEnabled step failed"
  else if (fn.isConstOf ``ite) && args.size ≥ 5 then
    -- ite {α} c inst t e ; condition `b = true` with an opaque `b`
    let c := args[1]!
    let some (_, b, tr) := c.eq? | throwError "sail_eval: stuck condition{indentExpr c}"
    unless tr.isConstOf ``Bool.true do throwError "sail_eval: stuck condition{indentExpr c}"
    let some (lit, pb) ← evalBool facts b | throwError "sail_eval: cannot evaluate{indentExpr b}"
    let lvl ← getLevel args[0]!
    let (branch, eqPf) :=
      if lit then
        (args[3]!, mkAppN (mkConst ``if_pos [lvl]) #[c, args[2]!, pb, args[0]!, args[3]!, args[4]!])
      else
        (args[4]!, mkAppN (mkConst ``if_neg [lvl]) #[c, args[2]!,
          mkApp2 (mkConst ``ne_true_of_false) b pb, args[0]!, args[3]!, args[4]!])
    let rest ← mkFreshExprMVar (← mkEq (mkAppN branch (args[5:].toArray.push σ)) rhs)
    let pf ← mkEqTrans (← mkCongrFun (mkAppN eqPf #[]) σ) rest
    unless ← assignChecked g pf do throwError "sail_eval: ite step failed"
    sailEval ce facts rest.mvarId!
  else
    throwError "sail_eval: stuck at{indentExpr P}"

/-- The `ceB` facts of `DecEnv`. -/
def decEnvFacts : Array Name := #[
  ``DecEnv.ce_Ext_M,
  ``DecEnv.ce_Ext_A,
  ``DecEnv.ce_Ext_F,
  ``DecEnv.ce_Ext_D,
  ``DecEnv.ce_Ext_B,
  ``DecEnv.ce_Ext_H,
  ``DecEnv.ce_Ext_Zic64b,
  ``DecEnv.ce_Ext_Zicbom,
  ``DecEnv.ce_Ext_Zicbop,
  ``DecEnv.ce_Ext_Zicboz,
  ``DecEnv.ce_Ext_Zicfilp,
  ``DecEnv.ce_Ext_Zicfiss,
  ``DecEnv.ce_Ext_Zicntr,
  ``DecEnv.ce_Ext_Zicond,
  ``DecEnv.ce_Ext_Zicsr,
  ``DecEnv.ce_Ext_Zifencei,
  ``DecEnv.ce_Ext_Zihintntl,
  ``DecEnv.ce_Ext_Zihintpause,
  ``DecEnv.ce_Ext_Zihpm,
  ``DecEnv.ce_Ext_Zimop,
  ``DecEnv.ce_Ext_Zmmul,
  ``DecEnv.ce_Ext_Zaamo,
  ``DecEnv.ce_Ext_Zabha,
  ``DecEnv.ce_Ext_Zacas,
  ``DecEnv.ce_Ext_Zalrsc,
  ``DecEnv.ce_Ext_Zama16b,
  ``DecEnv.ce_Ext_Zawrs,
  ``DecEnv.ce_Ext_Za64rs,
  ``DecEnv.ce_Ext_Za128rs,
  ``DecEnv.ce_Ext_Zfa,
  ``DecEnv.ce_Ext_Zfbfmin,
  ``DecEnv.ce_Ext_Zfh,
  ``DecEnv.ce_Ext_Zfhmin,
  ``DecEnv.ce_Ext_Zfinx,
  ``DecEnv.ce_Ext_Zdinx,
  ``DecEnv.ce_Ext_Zca,
  ``DecEnv.ce_Ext_Zcb,
  ``DecEnv.ce_Ext_Zcd,
  ``DecEnv.ce_Ext_Zcf,
  ``DecEnv.ce_Ext_Zcmop,
  ``DecEnv.ce_Ext_C,
  ``DecEnv.ce_Ext_Zba,
  ``DecEnv.ce_Ext_Zbb,
  ``DecEnv.ce_Ext_Zbc,
  ``DecEnv.ce_Ext_Zbkb,
  ``DecEnv.ce_Ext_Zbkc,
  ``DecEnv.ce_Ext_Zbkx,
  ``DecEnv.ce_Ext_Zbs,
  ``DecEnv.ce_Ext_Ziccamoa,
  ``DecEnv.ce_Ext_Ziccamoc,
  ``DecEnv.ce_Ext_Ziccif,
  ``DecEnv.ce_Ext_Zicclsm,
  ``DecEnv.ce_Ext_Ziccrse,
  ``DecEnv.ce_Ext_Zknd,
  ``DecEnv.ce_Ext_Zkne,
  ``DecEnv.ce_Ext_Zknh,
  ``DecEnv.ce_Ext_Zkr,
  ``DecEnv.ce_Ext_Zksed,
  ``DecEnv.ce_Ext_Zksh,
  ``DecEnv.ce_Ext_Zkt,
  ``DecEnv.ce_Ext_Zhinx,
  ``DecEnv.ce_Ext_Zhinxmin,
  ``DecEnv.ce_Ext_Zvl32b,
  ``DecEnv.ce_Ext_Zvl64b,
  ``DecEnv.ce_Ext_Zvl128b,
  ``DecEnv.ce_Ext_Zvl256b,
  ``DecEnv.ce_Ext_Zvl512b,
  ``DecEnv.ce_Ext_Zvl1024b,
  ``DecEnv.ce_Ext_Zvkt,
  ``DecEnv.ce_Ext_Zvkn,
  ``DecEnv.ce_Ext_Zvknc,
  ``DecEnv.ce_Ext_Zvkng,
  ``DecEnv.ce_Ext_Zvks,
  ``DecEnv.ce_Ext_Zvksc,
  ``DecEnv.ce_Ext_Zvksg,
  ``DecEnv.ce_Ext_Sscofpmf,
  ``DecEnv.ce_Ext_Ssstateen,
  ``DecEnv.ce_Ext_Sstc,
  ``DecEnv.ce_Ext_Sv32,
  ``DecEnv.ce_Ext_Svade,
  ``DecEnv.ce_Ext_Svadu,
  ``DecEnv.ce_Ext_Svinval,
  ``DecEnv.ce_Ext_Smcntrpmf,
  ``DecEnv.ce_Ext_Smmpm,
  ``DecEnv.ce_Ext_Smnpm,
  ``DecEnv.ce_Ext_Smstateen,
  ``DecEnv.ce_Ext_Ssqosid]

/-- Replace every closed, non-literal `BitVec` subterm of `e` by the literal it evaluates to.
Returns the new term and a proof `e = e'` (`none` if nothing changed). Each literal is justified by
`decide`, so the kernel evaluates it; the elaborator's unifier never compares the two forms. -/
partial def normBV (e : Expr) : MetaM (Expr × Option Expr) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return (e, none)
  let ty ← whnfR (← inferType e)
  if ty.isAppOfArity ``BitVec 1 then
    if e.isAppOfArity ``BitVec.ofNat 2 && (e.getArg! 1).nat?.isSome then return (e, none)
    let w := ty.appArg!
    let nE ← Meta.reduce (mkApp2 (mkConst ``BitVec.toNat) w e)
    if let some n := nE.rawNatLit? <|> nE.nat? then
      let lit := mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit n)
      return (lit, some (← mkDecideProof (← mkEq e lit)))
    return (e, none)
  unless e.isApp do return (e, none)
  if ← isProp ty then return (e, none)
  let f := e.getAppFn
  let args := e.getAppArgs
  let mut acc := f
  let mut accPf : Option Expr := none
  for a in args do
    let (a', pa) ← if (← isType a) || (← isProof a) then pure (a, none) else normBV a
    match accPf, pa with
    | none, none => acc := mkApp acc a
    | some pf, none => accPf := some (← mkCongrFun pf a); acc := mkApp acc a
    | none, some pa' =>
      try accPf := some (← mkCongrArg acc pa'); acc := mkApp acc a'
      catch _ => return (e, none)
    | some pf, some pa' =>
      try accPf := some (← mkCongr pf pa'); acc := mkApp acc a'
      catch _ => return (e, none)
  return (acc, accPf)

theorem ok_congr {α : Type} {x y : α} (σ : SState) (h : x = y) :
    (EStateM.Result.ok x σ : EStateM.Result (Sail.Error exception) SState α) = .ok y σ := by
  rw [h]

/-- `sail_decode h` proves `ext_decode w σ = .ok ins σ` (or the compressed decoder) for a concrete
word `w`, from `h : DecEnv σ`; `ins` may be left as a metavariable, in which case it is computed
with all `BitVec` fields evaluated to literals. -/
elab "sail_decode " h:term : tactic => withMainContext do
  let h ← elabTerm h none
  let ce ← mkAppM ``ce_eq #[← mkAppM ``DecEnv.regs #[h]]
  let facts ← decEnvFacts.mapM fun n => mkAppM n #[h]
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := t.eq? | throwError "sail_decode: not an equation"
  let .app (.app _ X) σ := rhs | throwError "sail_decode: rhs is not `.ok _ σ`"
  let raw ← mkFreshExprMVar (← inferType X)
  let resTy ← inferType rhs
  let rawOk := mkAppN (mkConst ``EStateM.Result.ok resTy.getAppFn.constLevels!)
    (resTy.getAppArgs ++ #[raw, σ])
  let g1 ← mkFreshExprMVar (← mkEq lhs rawOk)
  sailEval ce facts g1.mvarId!
  let (X', p) ← normBV (← instantiateMVars raw)
  let pf ← match p with
    | none => pure g1
    | some p => mkEqTrans g1 (← mkAppM ``ok_congr #[σ, p])
  unless ← assignChecked g pf do throwError "sail_decode: decoded{indentExpr X'}\nexpected{indentExpr X}"
  replaceMainGoal []

/-! ## Matching decoded instructions

`Matches fp i ins`: the Sail instruction `ins` refines the user-model instruction `i`, witnessed by
one of the step-refinement theorems (`exec_refines` via `toSail`, `exec_refines_mem` via
`toSailMem`, `exec_refines_amo` via `toSailAmo`, the floating-point map `fp` — `toSailFP` in the
patched build —, no-ops, traps), or `ins` is a compressed instruction that Sail executes as an
expansion matching `i`. -/

/-! ## Prefetch hints

Sail decodes `ori x0, rs1, imm` with `imm[4:0] ∈ {0, 1, 3}` as a `Zicbop` prefetch. Its execution
translates the cache-block address and runs the PMP/PMA checks, swallowing every outcome; in machine
mode with `MemEnv` it never throws and changes nothing (the address is cache-block aligned, so the
PMA check never reaches its "misaligned cache access" internal error). -/

theorem pmaCheck_prefetch {σ : SState} (hm : MemEnv σ) (a : BitVec 64) (p : cbop_zicbop)
    (hal : a.toNat % 64 = 0) :
    ∃ r, pmaCheck (.Physaddr a) 64 (.CacheAccess (.CB_prefetch p)) .PBMT_PMA false σ = .ok r σ := by
  obtain ⟨regs, hr⟩ := hm.pma
  simp only [pmaCheck, LeanRV64D.SailME.run, PreSail.PreSailME.run, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.pure,
      ExceptT.bindCont, bind, EStateM.bind, pure, EStateM.pure, EStateM.map, Functor.map,
      readReg_of_get hr]
  have hal' : is_aligned_paddr (.Physaddr a) 64 = true := by
    simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq, Int.ofNat_eq_natCast]; rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact_mod_cast hal
  cases hmr : matching_pma_region regs (physaddr.Physaddr a) 64 with
  | none =>
    cases p <;> simp [accessFaultFromAccessType, LeanRV64D.SailME.throw, PreSail.PreSailME.throw,
      EStateM.map, EStateM.bind, EStateM.pure, ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw,
      ExceptT.mk, pure]
  | some r =>
    obtain ⟨base, size, attrs, idt⟩ := r
    cases p <;>
    · simp only [accessFaultFromAccessType, mag_pma_check, is_mag_applicable_access, hal',
        LeanRV64D.Functions.not, pure, EStateM.map, EStateM.bind, EStateM.pure, ExceptT.bindCont,
        Bool.true_or, if_true]
      first
      | (cases (override_PMA attrs page_based_mem_type.PBMT_PMA).readable <;>
          simp [EStateM.pure, EStateM.map, EStateM.bind, ExceptT.bindCont, bind, pure]; done)
      | (cases (override_PMA attrs page_based_mem_type.PBMT_PMA).writable <;>
          simp [EStateM.pure, EStateM.map, EStateM.bind, ExceptT.bindCont, bind, pure]; done)
      | (cases (override_PMA attrs page_based_mem_type.PBMT_PMA).executable <;>
          simp [EStateM.pure, EStateM.map, EStateM.bind, ExceptT.bindCont, bind, pure]; done)

theorem cache_block_aligned (x : BitVec 64) :
    (x &&& ~~~(zero_extend (m := 64) (ones (n := plat_cache_block_size_exp)))).toNat % 64 = 0 := by
  generalize hy : (x &&& ~~~(zero_extend (m := 64) (ones (n := plat_cache_block_size_exp)))) = y
  have h1 : y &&& 63#64 = 0#64 := by
    subst hy
    simp only [plat_cache_block_size_exp, zero_extend, ones, Sail.BitVec.zeroExtend, sail_ones, BitVec.zero_eq]
    bv_decide
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_and] at h2
  have h3 : (63#64).toNat = 2 ^ 6 - 1 := rfl
  rw [h3, Nat.and_two_pow_sub_one_eq_mod] at h2
  simpa using h2

theorem execute_zicbop {s : State} {σ : SState} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (cbop : cbop_zicbop) (rs1 : Reg) (off : BitVec 12) :
    execute (.ZICBOP (cbop, rr rs1, off)) σ = .ok RETIRE_SUCCESS σ := by
  delta execute; dsimp only
  simp only [execute_ZICBOP, bind, EStateM.bind, h.rX]
  rw [get_transformed_data_addr_eq h he hm]
  obtain ⟨m, hm1, hm2⟩ := hm.mstatus
  generalize hA : (s.getX rs1 + ((s.getX rs1 + sign_extend off &&&
    ~~~zero_extend (m := 64) (ones (n := plat_cache_block_size_exp))) - s.getX rs1)) = A
  have hal : A.toNat % 64 = 0 := by
    subst hA
    have e : ∀ a b : BitVec 64, a + (b - a) = b := fun a b => by bv_omega
    rw [e]; exact cache_block_aligned _
  have hw : ((2 : Int) ^ (plat_cache_block_size_exp : Int)).toNat = 64 := by decide
  obtain ⟨r, hr⟩ := pmaCheck_prefetch hm A cbop hal
  simp only [pure, EStateM.pure, EStateM.bind,
    translateAddr_eq he hm A (.CacheAccess (.CB_prefetch cbop)) rfl]
  simp only [readReg_of_get hm1, readReg_of_get he.priv, effectivePrivilege, hm2, hw,
    phys_access_check, pmpCheck_eq hm, hr, EStateM.bind, bind, pure, EStateM.pure]
  have hb : ((MemoryAccessType.CacheAccess (cacheop.CB_prefetch cbop) : MemoryAccessType mem_payload)
      != MemoryAccessType.InstructionFetch () && (0#1 == 1#1)) = false := by simp
  rw [if_neg (by rw [hb]; decide)]
  simp only [EStateM.pure, pmpCheck_eq hm, hr]
  cases r <;> rfl

theorem exec_opImm_x0 (op : IOp) (rs1 : Reg) (imm : BitVec 12) (s : State) (len : BitVec 64) :
    exec (.opImm op 0 rs1 imm) len s = .ok (s.next len) := by
  simp [exec, State.setX, pure, Except.pure]

/-- The non-compressed cases of `Matches`. -/
inductive MatchesBase (fp : Instr → Option instruction) : Instr → instruction → Prop
  | core {i ins} : toSail i = some ins → MatchesBase fp i ins
  | mem {i ins} : toSailMem i = some ins → MatchesBase fp i ins
  | amo {i ins} (aq rl : Bool) : toSailAmo aq rl i = some ins → MatchesBase fp i ins
  | fp {i ins} : fp i = some ins → MatchesBase fp i ins
  | nop {i ins} : (∀ s len, exec i len s = .ok (s.next len)) → NopStep ins → MatchesBase fp i ins
  /-- A `Zicbop` prefetch hint for an instruction that only advances `pc` (`ori x0, …`). -/
  | prefetch {i cbop rs1 off} : (∀ s len, exec i len s = .ok (s.next len)) →
      MatchesBase fp i (.ZICBOP (cbop, rr rs1, off))
  | ecall : MatchesBase fp .ecall (.ECALL ())
  | ebreak : MatchesBase fp .ebreak (.EBREAK ())
  /-- `ins` writes one integer register as `i` does (aliases Sail decodes to a different
  instruction, e.g. `zext.h` = `packw rd, rs1, x0`). -/
  | reg {i ins} {rd : Reg} {g : State → BitVec 64} : RegStep ins (fun s => s.setX rd (g s)) →
      (∀ s len, exec i len s = .ok ((s.setX rd (g s)).next len)) → MatchesBase fp i ins
  /-- The user model never executes `i` successfully (e.g. a CSR other than `fflags`/`frm`/`fcsr`),
  so there is no successful step to refine. -/
  | fails {i ins} : (∀ s len, ∃ e, exec i len s = .error e) → MatchesBase fp i ins

/-- `Matches fp i ins`: either a base match, or `ins` is a compressed instruction that Sail executes
as (one `ExecuteAs` step to) a base match. -/
inductive Matches (fp : Instr → Option instruction) : Instr → instruction → Prop
  | base {i ins} : MatchesBase fp i ins → Matches fp i ins
  | expand {i b c} : ExpandsTo c b → MatchesBase fp i b → Matches fp i c

theorem ntl_nop (op : ntl_type) : NopStep (.NTL op) := fun _ _ => rfl
theorem pause_nop : NopStep (.PAUSE ()) := fun _ _ => rfl
theorem c_nop_nop (imm : BitVec 6) : NopStep (.C_NOP imm) := fun _ _ => rfl

theorem zexth_eq (a : BitVec 64) :
    zero_extend (m := 64) (Sail.BitVec.extractLsb a 15 0) = evalOp .packw a 0 := by
  simp only [evalOp, RV64.packw, zero_extend, Sail.BitVec.extractLsb, Sail.BitVec.zeroExtend]
  bv_decide

/-- Sail decodes `packw rd, rs1, x0` as `zext.h rd, rs1`. -/
theorem zexth_regStep (rd rs1 : Reg) :
    RegStep (.ZBB_EXTOP (rr rs1, rr rd, .ZEXTH))
      (fun s => s.setX rd (evalOp .packw (s.getX rs1) (s.getX 0))) := by
  intro s σ h
  have : execute (.ZBB_EXTOP (rr rs1, rr rd, .ZEXTH)) σ =
      skeleton_unary (rr rs1) (rr rd) (fun a => evalOp .packw a 0) σ := by
    delta execute; dsimp only
    simp only [execute_ZBB_EXTOP, skeleton_unary, zexth_eq]
  refine ⟨_, _, this.trans (skeleton_unary_R h rs1 rd _), ?_⟩
  simpa [State.getX] using h.setX rd (evalOp .packw (s.getX rs1) 0)

theorem exec_op_x0 (op : ROp) (rs1 rs2 : Reg) (s : State) (len : BitVec 64) :
    exec (.op op 0 rs1 rs2) len s = .ok (s.next len) := by
  simp [exec, State.setX, pure, Except.pure]

/-- Evaluate the user decoder on a concrete word: closes `decode32 w = some ?i` (or `decode16`). -/
elab "user_decode" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := t.eq? | throwError "user_decode: not an equation"
  let v ← Meta.reduce lhs
  -- turn `{ toFin := ⟨n, _⟩ }` back into the literal `BitVec.ofNat w n`
  let v ← Meta.transform v (post := fun e => do
    if e.isAppOfArity ``BitVec.ofFin 2 then
      let fin := e.appArg!
      if fin.isAppOfArity ``Fin.mk 3 then
        if let some n := (fin.getArg! 1).rawNatLit? <|> (fin.getArg! 1).nat? then
          let w := e.getArg! 0
          return .done (mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit n))
    return .continue)
  unless ← isDefEq rhs v do throwError "user_decode: decoder returned{indentExpr v}"
  g.assign (← mkEqRefl lhs)
  replaceMainGoal []

theorem expandsTo_of {c b : instruction} {v : ExecutionResult}
    (h : ∀ σ : SState, execute c σ = (pure v : SailM ExecutionResult) σ) (hv : v = .ExecuteAs b) :
    ExpandsTo c b := fun σ => by rw [h σ, hv]; rfl

/-- For a goal `Matches fp i c` with `c` a compressed Sail instruction, compute its expansion `b`
(normalized) and reduce the goal to `Matches fp i b`. -/
elab "sail_expand" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Matches 3 do throwError "sail_expand: not a Matches goal"
  let c := t.getArg! 2
  let P ← sailHead (mkApp (mkConst ``execute) c)
  unless P.isAppOfArity ``Pure.pure 4 do throwError "sail_expand: not a pure instruction"
  let v := P.getArg! 3
  let v' ← whnfD v
  unless v'.isAppOfArity ``ExecutionResult.ExecuteAs 1 do throwError "sail_expand: no expansion"
  let (b', pb) ← normBV v'.appArg!
  let hv ← match pb with
    | none => mkEqRefl v'
    | some pb => mkCongrArg (mkConst ``ExecutionResult.ExecuteAs) pb
  let hv ← mkExpectedTypeHint hv (← mkEq v (mkApp (mkConst ``ExecutionResult.ExecuteAs) b'))
  let h ← withLocalDeclD `σ (mkConst ``SState) fun σ => do
    mkLambdaFVars #[σ] (← mkEqRefl (mkApp (mkConst ``execute) c |>.app σ))
  let h ← mkExpectedTypeHint h (← withLocalDeclD `σ (mkConst ``SState) fun σ => do
    mkForallFVars #[σ] (← mkEq (mkApp (mkApp (mkConst ``execute) c) σ) (mkApp P σ)))
  let hexp ← mkAppM ``expandsTo_of #[h, hv]
  let sub ← mkFreshExprMVar (mkApp3 (mkConst ``MatchesBase) (t.getArg! 0) (t.getArg! 1) b')
  g.assign (← mkAppM ``Matches.expand #[hexp, sub])
  replaceMainGoal [sub.mvarId!]

/-- Prove `MatchesBase fp i ins` for concrete `i`, `ins`. -/
syntax "sail_match_base" : tactic
macro_rules
  | `(tactic| sail_match_base) => `(tactic| first
    | exact MatchesBase.core rfl
    | exact MatchesBase.mem rfl
    | exact MatchesBase.amo _ _ rfl
    | exact MatchesBase.ecall
    | exact MatchesBase.ebreak
    | exact MatchesBase.fp rfl
    | (refine MatchesBase.nop ?_ (ntl_nop _); exact exec_op_x0 _ _ _)
    | (refine MatchesBase.nop ?_ pause_nop; exact fun _ _ => rfl)
    | (refine MatchesBase.nop ?_ (fence_nop _ _ _ _ _); exact fun _ _ => rfl)
    | (refine MatchesBase.nop ?_ fence_tso_nop; exact fun _ _ => rfl)
    | (refine MatchesBase.nop ?_ (fencei_nop _ _ _); exact fun _ _ => rfl)
    | (refine MatchesBase.nop ?_ (c_nop_nop _); exact fun _ _ => rfl)
    | (refine MatchesBase.reg (zexth_regStep _ _) ?_; exact fun _ _ => rfl)
    | (refine MatchesBase.prefetch ?_; exact exec_opImm_x0 _ _ _)
    | exact MatchesBase.fails (fun _ _ => ⟨_, rfl⟩))

/-- Prove `Matches fp i ins` for concrete `i`, `ins`. -/
syntax "sail_match" : tactic
macro_rules
  | `(tactic| sail_match) => `(tactic| first
    | (refine Matches.base ?_; sail_match_base)
    | (sail_expand; sail_match_base))

/-! ## Decode certificates

`Cert32 fp w i ins`: the user model decodes the 32-bit word `w` to `i`, Sail decodes it (in every
state satisfying `DecEnv`) to `ins`, without changing the state, and `ins` refines `i`.
`Cert16` is the same for a 16-bit (compressed) parcel. `decode_cert` proves either for a concrete
word, computing `i` and `ins`. -/

structure Cert32 (fp : Instr → Option instruction) (w : BitVec 32) (i : Instr) (ins : instruction) :
    Prop where
  user : decode32 w = some i
  sail : ∀ σ, DecEnv σ → ext_decode w σ = .ok ins σ
  refines : Matches fp i ins

structure Cert16 (fp : Instr → Option instruction) (h : BitVec 16) (i : Instr) (ins : instruction) :
    Prop where
  user : decode16 h = some i
  sail : ∀ σ, DecEnv σ → ext_decode_compressed h σ = .ok ins σ
  refines : Matches fp i ins

set_option hygiene false in
/-- Prove `Cert32 fp w ?i ?ins` / `Cert16 fp h ?i ?ins` for a concrete word. -/
macro "decode_cert" : tactic => `(tactic| (
  constructor
  · user_decode
  · intro σ hσ; sail_decode hσ
  · sail_match))

end RV64.User.SailRefine
