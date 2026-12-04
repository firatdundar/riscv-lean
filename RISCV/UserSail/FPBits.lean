import RISCV.User.Exec
import LeanRV64D.DextInsts
import LeanRV64D.FextInsts
import LeanRV64D.Classify
import LeanRV64D.FloatClassify
import Std.Tactic.BVDecide

/-!
# Bit-level bridges between the user model's floating-point helpers and Sail's

The user model implements `fmin`/`fmax` and `fclass` itself on raw `Nat` encodings
(`RV64.User.fminmaxN`, `RV64.User.fclassN`, via `SoftFloat.decode`), whereas Sail implements them
with its own bit-vector predicates (`fle_D`, `f_is_NaN_D`, `float_classify`, ...). This file proves
the two agree on every input (by reduction to bit-vector formulas and `bv_decide`), together with
the NaN-boxing correspondences (`nan_box`/`nan_unbox` vs `boxS`/`unboxS`).

All other floating-point operations need no such bridge: with the de-axiomatized Sail
(`scripts/deaxiomatize_sail.py --shared`), Sail's `riscv_f64Add` etc. *are* the `SoftFloat.Sail`
functions the user model calls.
-/

open LeanRV64D.Functions LeanRV64D.Defs
open RV64.User

set_option linter.unusedSimpArgs false

namespace RV64.User.SailRefine.FPBits

theorem zero_eq' (n : Nat) : BitVec.zero n = 0#n := rfl
theorem ofNat_le' (m n : Nat) : (Int.ofNat m ≤ Int.ofNat n) = (m ≤ n) := propext Int.ofNat_le
theorem ofNat_lt' (m n : Nat) : (Int.ofNat m < Int.ofNat n) = (m < n) := propext Int.ofNat_lt
theorem getElem!_bv {n : Nat} (x : BitVec n) (i : Nat) (h : i < n) : x[i]! = x.getLsbD i := by
  simp [h, BitVec.getLsbD_eq_getElem]

/-! ## NaN boxing -/

/-- Sail's `nan_unbox` from a 64-bit register is the user model's `unboxS`. -/
theorem nan_unbox_eq (v : BitVec 64) : nan_unbox (m := 32) v = unboxS v := by
  simp only [nan_unbox, unboxS, Sail.BitVec.length, Sail.BitVec.extractLsb, ones, canonical_NaN,
    canonicalNaNS]
  simp only [sail_ones, zeros, BitVec.extractLsb, BEq.beq, decide_eq_true_eq]
  rfl

/-- Sail's `nan_box` into a 64-bit register is the user model's `boxS`. -/
theorem nan_box_eq (v : BitVec 32) : (nan_box (n := 8 * 8) v : BitVec 64) = boxS v := by
  simp only [nan_box, boxS, Sail.BitVec.length, ones]
  simp [sail_ones]
  rfl

theorem classify_sign (f : SoftFloat.Fmt) (a : Nat) :
    (classify f a).2.2.1 = (SoftFloat.decode f a).sign := by
  simp only [classify]; split <;> simp_all [SoftFloat.Val.sign]

macro "float_unfold" : tactic => `(tactic| simp only [float_is_snan, float_is_qnan, float_is_nan,
  float_is_zero, float_is_subnormal, float_is_normal, float_is_inf, float_is_positive,
  float_decompose, Sail.BitVec.length, is_all_ones, is_all_zeros, is_highest_zero, is_highest_one,
  Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.access, sail_ones, zero_eq'])

/-! ## Format `f64` -/

/-- Bit-level view of `RV64.User.classify` on a 64-bit pattern. -/
theorem classify_f64 (a : BitVec 64) :
    classify .f64 a.toNat =
      (a.extractLsb' 52 11 = BitVec.allOnes 11 && a.extractLsb' 0 52 != 0,
       a.extractLsb' 52 11 = BitVec.allOnes 11 && a.extractLsb' 0 52 != 0 && !a.getLsbD 51,
       !(a.extractLsb' 52 11 = BitVec.allOnes 11 && a.extractLsb' 0 52 != 0) && a.getLsbD 63,
       a.extractLsb' 52 11 = 0 && a.extractLsb' 0 52 = 0) := by
  have hs : a.toNat.testBit (11 + 52) = a.getLsbD 63 := by simp [BitVec.testBit_toNat]
  have he : (a.toNat >>> 52) % 2 ^ 11 = (a.extractLsb' 52 11).toNat := by
    simp [BitVec.extractLsb'_toNat]
  have hf : a.toNat % 2 ^ 52 = (a.extractLsb' 0 52).toNat := by simp [BitVec.extractLsb'_toNat]
  have hq : (a.toNat % 2 ^ 52).testBit (52 - 1) = a.getLsbD 51 := by
    rw [Nat.testBit_mod_two_pow]; simp [BitVec.testBit_toNat]
  simp only [classify, SoftFloat.decode, SoftFloat.Fmt.f64, SoftFloat.Fmt.expMax]
  rw [hs, hq, he, hf]
  generalize a.extractLsb' 52 11 = e
  generalize a.extractLsb' 0 52 = m
  have h1 : (e.toNat == 2 ^ 11 - 1) = decide (e = BitVec.allOnes 11) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h2 : (m.toNat == 0) = decide (m = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h3 : (e.toNat == 0) = decide (e = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  rw [h1, h2, h3]
  by_cases ha : e = BitVec.allOnes 11 <;> by_cases hm : m = 0 <;> by_cases h0 : e = 0 <;>
    simp_all [SoftFloat.Val.sign]

theorem mag_f64 (a : BitVec 64) : SoftFloat.mag .f64 a.toNat = (a.setWidth 63).toNat := by
  simp [SoftFloat.mag, SoftFloat.Fmt.f64]

theorem ltVal_f64 (a b : BitVec 64) : SoftFloat.ltVal .f64 a.toNat b.toNat =
    let sa := !(a.extractLsb' 52 11 = BitVec.allOnes 11 && a.extractLsb' 0 52 != 0) && a.getLsbD 63
    let sb := !(b.extractLsb' 52 11 = BitVec.allOnes 11 && b.extractLsb' 0 52 != 0) && b.getLsbD 63
    if sa != sb then sa && !(a.setWidth 63 = 0 && b.setWidth 63 = 0)
    else if sa then decide (b.setWidth 63 < a.setWidth 63)
    else decide (a.setWidth 63 < b.setWidth 63) := by
  have ha := classify_sign .f64 a.toNat
  have hb := classify_sign .f64 b.toNat
  rw [classify_f64] at ha hb
  simp only [SoftFloat.ltVal, mag_f64, ← ha, ← hb, BitVec.lt_def]
  simp [BitVec.toNat_eq, Bool.beq_eq_decide_eq]

theorem eqVal_f64 (a b : BitVec 64) : SoftFloat.eqVal .f64 a.toNat b.toNat =
    (a == b || (a.setWidth 63 = 0 && b.setWidth 63 = 0)) := by
  simp [SoftFloat.eqVal, mag_f64, BitVec.toNat_eq, Bool.beq_eq_decide_eq]

/-- Sail's `fmin.d`/`fmax.d` on unboxed operands: (flags, result). -/
def sailMinMaxD (isMax : Bool) (a b : BitVec 64) : BitVec 5 × BitVec 64 :=
  if isMax then
    let (rs2_lt_rs1, fflags) := fle_D b a true
    (fflags,
      if f_is_NaN_D a && f_is_NaN_D b then canonical_NaN_D ()
      else if f_is_NaN_D a then b
      else if f_is_NaN_D b then a
      else if f_is_neg_zero_D a && f_is_pos_zero_D b then b
      else if f_is_neg_zero_D b && f_is_pos_zero_D a then a
      else if rs2_lt_rs1 then a else b)
  else
    let (rs1_lt_rs2, fflags) := fle_D a b true
    (fflags,
      if f_is_NaN_D a && f_is_NaN_D b then canonical_NaN_D ()
      else if f_is_NaN_D a then b
      else if f_is_NaN_D b then a
      else if f_is_neg_zero_D a && f_is_pos_zero_D b then a
      else if f_is_neg_zero_D b && f_is_pos_zero_D a then b
      else if rs1_lt_rs2 then a else b)

/-- The user model's `fmin`/`fmax` core agrees with Sail's on all inputs, flags included. -/
theorem fminmaxN_f64 (isMax : Bool) (a b : BitVec 64) :
    (BitVec.ofNat 5 (fminmaxN .f64 isMax a.toNat b.toNat).1,
     BitVec.ofNat 64 (fminmaxN .f64 isMax a.toNat b.toNat).2) = sailMinMaxD isMax a b := by
  simp only [fminmaxN, classify_f64, ltVal_f64, eqVal_f64]
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, apply_ite (BitVec.ofNat 5),
    apply_ite (BitVec.ofNat 64), BitVec.ofNat_toNat, BitVec.setWidth_eq, SoftFloat.nvIf,
    SoftFloat.flagNV, SoftFloat.Fmt.qnan, SoftFloat.Fmt.f64, SoftFloat.Fmt.expMax]
  cases isMax <;>
  · simp only [sailMinMaxD, fle_D, f_is_NaN_D, f_is_SNaN_D, f_is_neg_zero_D, f_is_pos_zero_D,
      fsplit_D, canonical_NaN_D, canonical_NaN, nvFlag, zeros, ones, sail_ones, zero_eq',
      Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.access, Sail.BitVec.toNatInt,
      ofNat_le', ofNat_lt', ge_iff_le, gt_iff_lt, ← BitVec.le_def, ← BitVec.lt_def,
      if_true, if_false, Bool.false_eq_true, Nat.reducePow, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd]
    simp only [getElem!_bv (n := 52) _ 51 (by decide)]
    simp only [Prod.mk.injEq]
    constructor <;> bv_decide

/-- The class Sail's `float_classify` computes for a 64-bit pattern. -/
def classD (a : BitVec 64) : float_class :=
  bif float_is_snan a then .float_class_snan
  else bif float_is_qnan a then .float_class_qnan
  else bif float_is_zero a then
    (bif float_is_positive a then .float_class_positive_zero else .float_class_negative_zero)
  else bif float_is_subnormal a then
    (bif float_is_positive a then .float_class_positive_subnormal
     else .float_class_negative_subnormal)
  else bif float_is_normal a then
    (bif float_is_positive a then .float_class_positive_normal else .float_class_negative_normal)
  else bif float_is_positive a then .float_class_positive_inf else .float_class_negative_inf

theorem classD_exhaustive (a : BitVec 64) :
    (float_is_snan a || float_is_qnan a || float_is_zero a || float_is_subnormal a ||
      float_is_normal a || float_is_inf a) = true := by
  float_unfold
  simp (disch := decide) only [getElem!_bv]
  bv_decide

theorem float_classify_f64 (a : BitVec 64) : ∀ σ, float_classify a σ = .ok (classD a) σ := by
  intro σ
  have hx := classD_exhaustive a
  unfold float_classify classD
  simp only [pure, bind]
  by_cases h1 : float_is_snan a
  · simp only [h1, if_true, cond_true]; rfl
  by_cases h2 : float_is_qnan a
  · simp only [h1, h2, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]; rfl
  by_cases h3 : float_is_zero a
  · simp only [h1, h2, h3, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
    cases float_is_positive a <;> rfl
  by_cases h4 : float_is_subnormal a
  · simp only [h1, h2, h3, h4, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
    cases float_is_positive a <;> rfl
  by_cases h5 : float_is_normal a
  · simp only [h1, h2, h3, h4, h5, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
    cases float_is_positive a <;> rfl
  have h6 : float_is_inf a = true := by simp_all
  simp only [h1, h2, h3, h4, h5, h6, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
  cases float_is_positive a <;> rfl

set_option maxRecDepth 20000 in
theorem fclassN_f64 (a : BitVec 64) : fclassN .f64 a.toNat =
    2 ^ (if a.extractLsb' 52 11 = BitVec.allOnes 11 then
          (if a.extractLsb' 0 52 = 0 then (if a.getLsbD 63 then 0 else 7)
           else if a.getLsbD 51 then 9 else 8)
        else if a.extractLsb' 52 11 = 0 then
          (if a.extractLsb' 0 52 = 0 then (if a.getLsbD 63 then 3 else 4)
           else if a.getLsbD 63 then 2 else 5)
        else if a.getLsbD 63 then 1 else 6) := by
  have hs : a.toNat.testBit (11 + 52) = a.getLsbD 63 := by simp [BitVec.testBit_toNat]
  have he : (a.toNat >>> 52) % 2 ^ 11 = (a.extractLsb' 52 11).toNat := by
    simp [BitVec.extractLsb'_toNat]
  have hf : a.toNat % 2 ^ 52 = (a.extractLsb' 0 52).toNat := by simp [BitVec.extractLsb'_toNat]
  have hq : (a.toNat % 2 ^ 52).testBit (52 - 1) = a.getLsbD 51 := by
    rw [Nat.testBit_mod_two_pow]; simp [BitVec.testBit_toNat]
  have hq2 : (BitVec.extractLsb' 0 52 a).toNat.testBit (52 - 1) = a.getLsbD 51 := by
    rw [← hf]; exact hq
  simp only [fclassN, SoftFloat.Fmt.f64, SoftFloat.Fmt.expMax]
  simp only [hs, he, hf, hq2]
  have h1 (e : BitVec 11) : (e.toNat == 2 ^ 11 - 1) = decide (e = BitVec.allOnes 11) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h2 (m : BitVec 52) : (m.toNat == 0) = decide (m = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h3 (e : BitVec 11) : (e.toNat == 0) = decide (e = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  simp only [h1, h2, h3, decide_eq_true_eq]

set_option maxRecDepth 20000 in
/-- The user model's `fclass` mask is Sail's one-hot encoding of `float_classify`. -/
theorem fclass_f64 (a : BitVec 64) :
    BitVec.ofNat 64 (fclassN .f64 a.toNat) =
      zero_extend (m := 64) (float_class_onehot_bits_forwards (classD a)) := by
  rw [fclassN_f64]
  unfold classD
  float_unfold
  simp (disch := decide) only [getElem!_bv]
  simp only [show (((64 : Nat) : Int) - 1).toNat = 63 from rfl,
    show (((52 : Nat) : Int) - 1).toNat = 51 from rfl]
  simp only [apply_ite (fun b : Nat => BitVec.ofNat 64 (2 ^ b)),
    Bool.apply_cond float_class_onehot_bits_forwards, Bool.apply_cond (zero_extend (m := 64))]
  simp only [float_class_onehot_bits_forwards, zero_extend, Sail.BitVec.zeroExtend,
    Nat.reducePow]
  bv_decide

/-! ## Format `f32` -/

/-- Bit-level view of `RV64.User.classify` on a 32-bit pattern. -/
theorem classify_f32 (a : BitVec 32) :
    classify .f32 a.toNat =
      (a.extractLsb' 23 8 = BitVec.allOnes 8 && a.extractLsb' 0 23 != 0,
       a.extractLsb' 23 8 = BitVec.allOnes 8 && a.extractLsb' 0 23 != 0 && !a.getLsbD 22,
       !(a.extractLsb' 23 8 = BitVec.allOnes 8 && a.extractLsb' 0 23 != 0) && a.getLsbD 31,
       a.extractLsb' 23 8 = 0 && a.extractLsb' 0 23 = 0) := by
  have hs : a.toNat.testBit (8 + 23) = a.getLsbD 31 := by simp [BitVec.testBit_toNat]
  have he : (a.toNat >>> 23) % 2 ^ 8 = (a.extractLsb' 23 8).toNat := by
    simp [BitVec.extractLsb'_toNat]
  have hf : a.toNat % 2 ^ 23 = (a.extractLsb' 0 23).toNat := by simp [BitVec.extractLsb'_toNat]
  have hq : (a.toNat % 2 ^ 23).testBit (23 - 1) = a.getLsbD 22 := by
    rw [Nat.testBit_mod_two_pow]; simp [BitVec.testBit_toNat]
  simp only [classify, SoftFloat.decode, SoftFloat.Fmt.f32, SoftFloat.Fmt.expMax]
  rw [hs, hq, he, hf]
  generalize a.extractLsb' 23 8 = e
  generalize a.extractLsb' 0 23 = m
  have h1 : (e.toNat == 2 ^ 8 - 1) = decide (e = BitVec.allOnes 8) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h2 : (m.toNat == 0) = decide (m = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h3 : (e.toNat == 0) = decide (e = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  rw [h1, h2, h3]
  by_cases ha : e = BitVec.allOnes 8 <;> by_cases hm : m = 0 <;> by_cases h0 : e = 0 <;>
    simp_all [SoftFloat.Val.sign]

theorem mag_f32 (a : BitVec 32) : SoftFloat.mag .f32 a.toNat = (a.setWidth 31).toNat := by
  simp [SoftFloat.mag, SoftFloat.Fmt.f32]

theorem ltVal_f32 (a b : BitVec 32) : SoftFloat.ltVal .f32 a.toNat b.toNat =
    let sa := !(a.extractLsb' 23 8 = BitVec.allOnes 8 && a.extractLsb' 0 23 != 0) && a.getLsbD 31
    let sb := !(b.extractLsb' 23 8 = BitVec.allOnes 8 && b.extractLsb' 0 23 != 0) && b.getLsbD 31
    if sa != sb then sa && !(a.setWidth 31 = 0 && b.setWidth 31 = 0)
    else if sa then decide (b.setWidth 31 < a.setWidth 31)
    else decide (a.setWidth 31 < b.setWidth 31) := by
  have ha := classify_sign .f32 a.toNat
  have hb := classify_sign .f32 b.toNat
  rw [classify_f32] at ha hb
  simp only [SoftFloat.ltVal, mag_f32, ← ha, ← hb, BitVec.lt_def]
  simp [BitVec.toNat_eq, Bool.beq_eq_decide_eq]

theorem eqVal_f32 (a b : BitVec 32) : SoftFloat.eqVal .f32 a.toNat b.toNat =
    (a == b || (a.setWidth 31 = 0 && b.setWidth 31 = 0)) := by
  simp [SoftFloat.eqVal, mag_f32, BitVec.toNat_eq, Bool.beq_eq_decide_eq]

/-- Sail's `fmin.s`/`fmax.s` on unboxed operands: (flags, result). -/
def sailMinMaxS (isMax : Bool) (a b : BitVec 32) : BitVec 5 × BitVec 32 :=
  if isMax then
    let (rs2_lt_rs1, fflags) := fle_S b a true
    (fflags,
      if f_is_NaN_S a && f_is_NaN_S b then canonical_NaN_S ()
      else if f_is_NaN_S a then b
      else if f_is_NaN_S b then a
      else if f_is_neg_zero_S a && f_is_pos_zero_S b then b
      else if f_is_neg_zero_S b && f_is_pos_zero_S a then a
      else if rs2_lt_rs1 then a else b)
  else
    let (rs1_lt_rs2, fflags) := fle_S a b true
    (fflags,
      if f_is_NaN_S a && f_is_NaN_S b then canonical_NaN_S ()
      else if f_is_NaN_S a then b
      else if f_is_NaN_S b then a
      else if f_is_neg_zero_S a && f_is_pos_zero_S b then a
      else if f_is_neg_zero_S b && f_is_pos_zero_S a then b
      else if rs1_lt_rs2 then a else b)

/-- The user model's `fmin`/`fmax` core agrees with Sail's on all inputs, flags included. -/
theorem fminmaxN_f32 (isMax : Bool) (a b : BitVec 32) :
    (BitVec.ofNat 5 (fminmaxN .f32 isMax a.toNat b.toNat).1,
     BitVec.ofNat 32 (fminmaxN .f32 isMax a.toNat b.toNat).2) = sailMinMaxS isMax a b := by
  simp only [fminmaxN, classify_f32, ltVal_f32, eqVal_f32]
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, apply_ite (BitVec.ofNat 5),
    apply_ite (BitVec.ofNat 32), BitVec.ofNat_toNat, BitVec.setWidth_eq, SoftFloat.nvIf,
    SoftFloat.flagNV, SoftFloat.Fmt.qnan, SoftFloat.Fmt.f32, SoftFloat.Fmt.expMax]
  cases isMax <;>
  · simp only [sailMinMaxS, fle_S, f_is_NaN_S, f_is_SNaN_S, f_is_neg_zero_S, f_is_pos_zero_S,
      fsplit_S, canonical_NaN_S, canonical_NaN, nvFlag, zeros, ones, sail_ones, zero_eq',
      Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.access, Sail.BitVec.toNatInt,
      ofNat_le', ofNat_lt', ge_iff_le, gt_iff_lt, ← BitVec.le_def, ← BitVec.lt_def,
      if_true, if_false, Bool.false_eq_true, Nat.reducePow, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd]
    simp only [getElem!_bv (n := 23) _ 22 (by decide)]
    simp only [Prod.mk.injEq]
    constructor <;> bv_decide

/-- The class Sail's `float_classify` computes for a 32-bit pattern. -/
def classS (a : BitVec 32) : float_class :=
  bif float_is_snan a then .float_class_snan
  else bif float_is_qnan a then .float_class_qnan
  else bif float_is_zero a then
    (bif float_is_positive a then .float_class_positive_zero else .float_class_negative_zero)
  else bif float_is_subnormal a then
    (bif float_is_positive a then .float_class_positive_subnormal
     else .float_class_negative_subnormal)
  else bif float_is_normal a then
    (bif float_is_positive a then .float_class_positive_normal else .float_class_negative_normal)
  else bif float_is_positive a then .float_class_positive_inf else .float_class_negative_inf

theorem classS_exhaustive (a : BitVec 32) :
    (float_is_snan a || float_is_qnan a || float_is_zero a || float_is_subnormal a ||
      float_is_normal a || float_is_inf a) = true := by
  float_unfold
  simp (disch := decide) only [getElem!_bv]
  bv_decide

theorem float_classify_f32 (a : BitVec 32) : ∀ σ, float_classify a σ = .ok (classS a) σ := by
  intro σ
  have hx := classS_exhaustive a
  unfold float_classify classS
  simp only [pure, bind]
  by_cases h1 : float_is_snan a
  · simp only [h1, if_true, cond_true]; rfl
  by_cases h2 : float_is_qnan a
  · simp only [h1, h2, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]; rfl
  by_cases h3 : float_is_zero a
  · simp only [h1, h2, h3, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
    cases float_is_positive a <;> rfl
  by_cases h4 : float_is_subnormal a
  · simp only [h1, h2, h3, h4, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
    cases float_is_positive a <;> rfl
  by_cases h5 : float_is_normal a
  · simp only [h1, h2, h3, h4, h5, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
    cases float_is_positive a <;> rfl
  have h6 : float_is_inf a = true := by simp_all
  simp only [h1, h2, h3, h4, h5, h6, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
  cases float_is_positive a <;> rfl

set_option maxRecDepth 20000 in
theorem fclassN_f32 (a : BitVec 32) : fclassN .f32 a.toNat =
    2 ^ (if a.extractLsb' 23 8 = BitVec.allOnes 8 then
          (if a.extractLsb' 0 23 = 0 then (if a.getLsbD 31 then 0 else 7)
           else if a.getLsbD 22 then 9 else 8)
        else if a.extractLsb' 23 8 = 0 then
          (if a.extractLsb' 0 23 = 0 then (if a.getLsbD 31 then 3 else 4)
           else if a.getLsbD 31 then 2 else 5)
        else if a.getLsbD 31 then 1 else 6) := by
  have hs : a.toNat.testBit (8 + 23) = a.getLsbD 31 := by simp [BitVec.testBit_toNat]
  have he : (a.toNat >>> 23) % 2 ^ 8 = (a.extractLsb' 23 8).toNat := by
    simp [BitVec.extractLsb'_toNat]
  have hf : a.toNat % 2 ^ 23 = (a.extractLsb' 0 23).toNat := by simp [BitVec.extractLsb'_toNat]
  have hq : (a.toNat % 2 ^ 23).testBit (23 - 1) = a.getLsbD 22 := by
    rw [Nat.testBit_mod_two_pow]; simp [BitVec.testBit_toNat]
  have hq2 : (BitVec.extractLsb' 0 23 a).toNat.testBit (23 - 1) = a.getLsbD 22 := by
    rw [← hf]; exact hq
  simp only [fclassN, SoftFloat.Fmt.f32, SoftFloat.Fmt.expMax]
  simp only [hs, he, hf, hq2]
  have h1 (e : BitVec 8) : (e.toNat == 2 ^ 8 - 1) = decide (e = BitVec.allOnes 8) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h2 (m : BitVec 23) : (m.toNat == 0) = decide (m = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h3 (e : BitVec 8) : (e.toNat == 0) = decide (e = 0) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  simp only [h1, h2, h3, decide_eq_true_eq]

set_option maxRecDepth 20000 in
/-- The user model's `fclass` mask is Sail's one-hot encoding of `float_classify`. -/
theorem fclass_f32 (a : BitVec 32) :
    BitVec.ofNat 64 (fclassN .f32 a.toNat) =
      zero_extend (m := 64) (float_class_onehot_bits_forwards (classS a)) := by
  rw [fclassN_f32]
  unfold classS
  float_unfold
  simp (disch := decide) only [getElem!_bv]
  simp only [show (((32 : Nat) : Int) - 1).toNat = 31 from rfl,
    show (((23 : Nat) : Int) - 1).toNat = 22 from rfl]
  simp only [apply_ite (fun b : Nat => BitVec.ofNat 64 (2 ^ b)),
    Bool.apply_cond float_class_onehot_bits_forwards, Bool.apply_cond (zero_extend (m := 64))]
  simp only [float_class_onehot_bits_forwards, zero_extend, Sail.BitVec.zeroExtend,
    Nat.reducePow]
  bv_decide

/-- `fmin`/`fmax` of the user model, per format, as Sail computes it. -/
theorem fminmaxop_d (isMax : Bool) (a b : BitVec 64) :
    fminmaxop isMax .d a b = sailMinMaxD isMax a b := fminmaxN_f64 isMax a b

theorem fminmaxop_s (isMax : Bool) (a b : BitVec 64) :
    fminmaxop isMax .s a b =
      ((sailMinMaxS isMax (unboxS a) (unboxS b)).1, boxS (sailMinMaxS isMax (unboxS a) (unboxS b)).2) := by
  rw [← fminmaxN_f32]; rfl

theorem fclassop_d (a : BitVec 64) :
    fclassop .d a = zero_extend (m := 64) (float_class_onehot_bits_forwards (classD a)) :=
  fclass_f64 a

theorem fclassop_s (a : BitVec 64) :
    fclassop .s a = zero_extend (m := 64) (float_class_onehot_bits_forwards (classS (unboxS a))) :=
  fclass_f32 (unboxS a)

end RV64.User.SailRefine.FPBits
