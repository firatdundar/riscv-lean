import RISCV.UserSail.Core
import RISCV.UserSail.FPBits
import RISCV.User.Call

/-!
# Refinement of the user model by Sail: F / D register instructions and `fcsr`

Extends `RISCV.User.SailRefine` to the floating-point register instructions of `RV64.User`
(`fma`, `fbin`, `fsqrt`, `fsgnj`, `fminmax`, `fcmp`, `fclass`, `fcvtFF`, `fcvtToInt`,
`fcvtOfInt`, `fmvToInt`, `fmvOfInt`) and to `Zicsr` instructions on `fflags`/`frm`/`fcsr`.
FP loads and stores are not covered here.

**Prerequisite.** The Sail package must be patched with
`scripts/deaxiomatize_sail.py .lake/packages/Lean_RV64D --shared --fix-flen`:
* `--shared` turns Sail's floating-point axioms into definitions that *are* the `SoftFloat.Sail`
  constants the user model calls, so both sides compute with literally the same functions;
* `--fix-flen` repairs a precedence bug of the generated Lean, without which Sail's F registers are
  8 bits wide (`flen = if true then 8 else 4 * 8`) and every FP register write is truncated to a
  byte — the unpatched model does **not** refine-relate to any faithful FP semantics.

**Relations.** `RF s σ`: the 32 F registers agree, and `fcsr = 0₂₄ ++ frm ++ fflags` (its
reserved upper bits are zero, as Sail's CSR writes keep them). `FPEnv σ`: `misa.F = misa.D = 1`,
`mstatus.FS ≠ Off` (needed for the `fcsr` CSR access checks; Sail sets `FS := Dirty` on every FP
state change, so it is preserved). The frame `SameCfgFP` additionally lets `f0..f31`, `fcsr` and
`mstatus` change.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace RV64.User.SailRefine

/-! ## The floating-point register file -/

/-- Value of `f r` in a Sail state. -/
def fread (r : BitVec 5) (σ : SState) : Option (BitVec 64) :=
  match r.toNat with
  | 0 => σ.regs.get? f0 | 1 => σ.regs.get? f1 | 2 => σ.regs.get? f2 | 3 => σ.regs.get? f3
  | 4 => σ.regs.get? f4 | 5 => σ.regs.get? f5 | 6 => σ.regs.get? f6 | 7 => σ.regs.get? f7
  | 8 => σ.regs.get? f8 | 9 => σ.regs.get? f9 | 10 => σ.regs.get? f10 | 11 => σ.regs.get? f11
  | 12 => σ.regs.get? f12 | 13 => σ.regs.get? f13 | 14 => σ.regs.get? f14
  | 15 => σ.regs.get? f15 | 16 => σ.regs.get? f16 | 17 => σ.regs.get? f17
  | 18 => σ.regs.get? f18 | 19 => σ.regs.get? f19 | 20 => σ.regs.get? f20
  | 21 => σ.regs.get? f21 | 22 => σ.regs.get? f22 | 23 => σ.regs.get? f23
  | 24 => σ.regs.get? f24 | 25 => σ.regs.get? f25 | 26 => σ.regs.get? f26
  | 27 => σ.regs.get? f27 | 28 => σ.regs.get? f28 | 29 => σ.regs.get? f29
  | 30 => σ.regs.get? f30 | _ => σ.regs.get? f31

/-- Sail state after writing `v` to `f r` (register map only). -/
def fwrite (r : BitVec 5) (v : BitVec 64) (σ : SState) : SState :=
  match r.toNat with
  | 0 => { σ with regs := σ.regs.insert f0 v } | 1 => { σ with regs := σ.regs.insert f1 v }
  | 2 => { σ with regs := σ.regs.insert f2 v } | 3 => { σ with regs := σ.regs.insert f3 v }
  | 4 => { σ with regs := σ.regs.insert f4 v } | 5 => { σ with regs := σ.regs.insert f5 v }
  | 6 => { σ with regs := σ.regs.insert f6 v } | 7 => { σ with regs := σ.regs.insert f7 v }
  | 8 => { σ with regs := σ.regs.insert f8 v } | 9 => { σ with regs := σ.regs.insert f9 v }
  | 10 => { σ with regs := σ.regs.insert f10 v } | 11 => { σ with regs := σ.regs.insert f11 v }
  | 12 => { σ with regs := σ.regs.insert f12 v } | 13 => { σ with regs := σ.regs.insert f13 v }
  | 14 => { σ with regs := σ.regs.insert f14 v } | 15 => { σ with regs := σ.regs.insert f15 v }
  | 16 => { σ with regs := σ.regs.insert f16 v } | 17 => { σ with regs := σ.regs.insert f17 v }
  | 18 => { σ with regs := σ.regs.insert f18 v } | 19 => { σ with regs := σ.regs.insert f19 v }
  | 20 => { σ with regs := σ.regs.insert f20 v } | 21 => { σ with regs := σ.regs.insert f21 v }
  | 22 => { σ with regs := σ.regs.insert f22 v } | 23 => { σ with regs := σ.regs.insert f23 v }
  | 24 => { σ with regs := σ.regs.insert f24 v } | 25 => { σ with regs := σ.regs.insert f25 v }
  | 26 => { σ with regs := σ.regs.insert f26 v } | 27 => { σ with regs := σ.regs.insert f27 v }
  | 28 => { σ with regs := σ.regs.insert f28 v } | 29 => { σ with regs := σ.regs.insert f29 v }
  | 30 => { σ with regs := σ.regs.insert f30 v } | _ => { σ with regs := σ.regs.insert f31 v }

/-- The Sail register backing `f r`. -/
def fidx (r : BitVec 5) : Register :=
  match r.toNat with
  | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6 | 7 => f7
  | 8 => f8 | 9 => f9 | 10 => f10 | 11 => f11 | 12 => f12 | 13 => f13 | 14 => f14 | 15 => f15
  | 16 => f16 | 17 => f17 | 18 => f18 | 19 => f19 | 20 => f20 | 21 => f21 | 22 => f22
  | 23 => f23 | 24 => f24 | 25 => f25 | 26 => f26 | 27 => f27 | 28 => f28 | 29 => f29
  | 30 => f30 | _ => f31

/-- `fnum (f i) = i + 1`; every other register maps to `0`. -/
def fnum : Register → Nat
  | f0 => 1 | f1 => 2 | f2 => 3 | f3 => 4 | f4 => 5 | f5 => 6 | f6 => 7 | f7 => 8
  | f8 => 9 | f9 => 10 | f10 => 11 | f11 => 12 | f12 => 13 | f13 => 14 | f14 => 15
  | f15 => 16 | f16 => 17 | f17 => 18 | f18 => 19 | f19 => 20 | f20 => 21 | f21 => 22
  | f22 => 23 | f23 => 24 | f24 => 25 | f25 => 26 | f26 => 27 | f27 => 28 | f28 => 29
  | f29 => 30 | f30 => 31 | f31 => 32 | _ => 0

theorem fnum_fidx (r : BitVec 5) : fnum (fidx r) = r.toNat + 1 := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · rfl)
  omega

theorem fidx_ne {r r' : BitVec 5} (h : r ≠ r') : fidx r ≠ fidx r' := by
  intro he
  have := congrArg fnum he
  rw [fnum_fidx, fnum_fidx] at this
  exact h (BitVec.eq_of_toNat_eq (by omega))

theorem fidx_ne_of_fnum {r : BitVec 5} {reg : Register} (h : fnum reg = 0) : fidx r ≠ reg := by
  rintro rfl; rw [fnum_fidx] at h; omega

theorem xnum_fidx (r : BitVec 5) : xnum (fidx r) = 0 := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · rfl)
  omega

/-- `fread r` only looks at register `fidx r`. -/
theorem fread_congr {r : BitVec 5} {σ σ' : SState}
    (h : ∀ reg, reg = fidx r → σ.regs.get? reg = σ'.regs.get? reg) : fread r σ = fread r σ' := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · simp only [fread]; exact h _ rfl)
  omega

/-- `fwrite r` only changes register `fidx r`. -/
theorem fwrite_get_of_ne {r : BitVec 5} {reg : Register} (v : BitVec 64) (σ : SState)
    (h : reg ≠ fidx r) : (fwrite r v σ).regs.get? reg = σ.regs.get? reg := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n
              · simp only [fidx, BitVec.toNat] at h
                simp only [fwrite, BitVec.toNat]
                have h' := Ne.symm h; simp [Std.ExtDHashMap.get?_insert, h'])
  omega

theorem fread_fwrite_self (r : BitVec 5) (v : BitVec 64) (σ : SState) :
    fread r (fwrite r v σ) = some v := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · simp only [fread, fwrite, BitVec.toNat, Std.ExtDHashMap.get?_insert_self]; rfl)
  omega

theorem fread_fwrite_of_ne {r r' : BitVec 5} (h : r' ≠ r) (v : BitVec 64) (σ : SState) :
    fread r' (fwrite r v σ) = fread r' σ := by
  apply fread_congr
  rintro reg rfl
  exact fwrite_get_of_ne v σ (fidx_ne h)

theorem fread_fwrite (r r' : BitVec 5) (v : BitVec 64) (σ : SState) :
    fread r' (fwrite r v σ) = if r' = r then some v else fread r' σ := by
  split
  · subst r'; exact fread_fwrite_self r v σ
  · exact fread_fwrite_of_ne ‹_› v σ

/-- Writing a register other than `f0..f31` leaves the floating-point register file unchanged. -/
theorem fread_insert_other {reg : Register} (hr : fnum reg = 0) (r : BitVec 5) (σ : SState)
    (v : RegisterType reg) : fread r { σ with regs := σ.regs.insert reg v } = fread r σ := by
  apply fread_congr
  rintro reg' rfl
  have h' : reg ≠ fidx r := fun h => fidx_ne_of_fnum hr h.symm
  simp [Std.ExtDHashMap.get?_insert, h']

theorem rF_bits_of_fread {r : BitVec 5} {σ : SState} {v : BitVec 64} (h : fread r σ = some v) :
    rF_bits (fregidx.Fregidx r) σ = .ok v σ := by
  obtain ⟨⟨n, hn⟩⟩ := r
  iterate 32 (rcases n with _ | n; · simp only [fread, BitVec.toNat] at h
                                     simp [rF_bits, rF, bind, EStateM.bind, pure, EStateM.pure,
                                       fregval_from_freg, Sail.BitVec.toNatInt, LeanRV64D.readReg,
                                       PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
                                       h, LeanRV64D.assert, PreSail.assert, hartSupports])
  omega

/-! ## Sail's floating-point register and `fcsr` accessors -/

theorem hart_F : hartSupports extension.Ext_F = true := by simp [hartSupports]
theorem hart_D : hartSupports extension.Ext_D = true := by simp [hartSupports]
theorem hart_Zfinx : hartSupports extension.Ext_Zfinx = false := by simp [hartSupports]
theorem flen_ge32 : (LeanRV64D.Functions.flen ≥b 32) = true := by decide
theorem flen_ge64 : (LeanRV64D.Functions.flen ≥b 64) = true := by decide
theorem neq_bool_tf : neq_bool true false = true := rfl
theorem not_false' : LeanRV64D.Functions.not false = true := rfl
theorem assert_true (msg : String) (σ : SState) : LeanRV64D.assert true msg σ = .ok () σ := rfl

/-- Discharge the configuration `assert`s of Sail's FP accessors (F supported, Zfinx not,
`flen = 64`). -/
macro "sail_asserts" : tactic => `(tactic| simp only [flen_ge32, flen_ge64, hart_F, hart_Zfinx,
  neq_bool_tf, not_false', Bool.true_and, assert_true, if_true, EStateM.bind])

theorem rF_or_X_D_of {r : BitVec 5} {σ : SState} {v : BitVec 64} (h : fread r σ = some v) :
    rF_or_X_D (fregidx.Fregidx r) σ = .ok v σ := by
  simp only [rF_or_X_D, rF_D, bind, EStateM.bind]
  sail_asserts
  exact rF_bits_of_fread h

theorem rF_or_X_S_of {r : BitVec 5} {σ : SState} {v : BitVec 64} (h : fread r σ = some v) :
    rF_or_X_S (fregidx.Fregidx r) σ = .ok (unboxS v) σ := by
  simp only [rF_or_X_S, rF_S, bind, EStateM.bind]
  sail_asserts
  simp only [rF_bits_of_fread h, pure, EStateM.pure]
  exact congrArg (fun x => EStateM.Result.ok x σ) (FPBits.nan_unbox_eq v)

/-- Sail's `mstatus` after an FP state change: `FS := Dirty`, `SD := 1`. -/
def mstDirty (m : BitVec 64) : BitVec 64 :=
  Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange m 14 13 (extStatus_map_forwards .Dirty))
    (64 -i 1) (64 -i 1) 1#1

theorem mstDirty_idem (m : BitVec 64) : mstDirty (mstDirty m) = mstDirty m := by
  simp only [mstDirty, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', extStatus_map_forwards]
  bv_decide

theorem mstDirty_FS (m : BitVec 64) : _get_Mstatus_FS (mstDirty m) ≠ 0 := by
  simp only [mstDirty, _get_Mstatus_FS, Sail.BitVec.updateSubrange, Sail.BitVec.extractLsb,
    Sail.BitVec.updateSubrange', BitVec.extractLsb, extStatus_map_forwards]
  bv_decide

theorem csr_name_write_callback_ok (name : String) (v : BitVec 64) (σ : SState)
    (h : ∃ c, csr_name_map_backwards name σ = .ok c σ) :
    csr_name_write_callback name v σ = .ok () σ := by
  obtain ⟨c, hc⟩ := h
  simp [csr_name_write_callback, bind, EStateM.bind, hc, pure, EStateM.pure]

theorem regs_insert_insert {σ : SState} {reg : Register} (v w : RegisterType reg) :
    (σ.regs.insert reg v).insert reg w = σ.regs.insert reg w :=
  Std.ExtDHashMap.ext_get? fun k => by
    simp only [Std.ExtDHashMap.get?_insert]
    split <;> rfl

theorem writeReg_eq {σ : SState} {reg : Register} (v : RegisterType reg) :
    LeanRV64D.writeReg reg v σ = .ok () { σ with regs := σ.regs.insert reg v } := rfl

theorem readReg_insert_self {σ : SState} {reg : Register} (v : RegisterType reg) :
    LeanRV64D.readReg reg { σ with regs := σ.regs.insert reg v } =
      .ok v { σ with regs := σ.regs.insert reg v } :=
  readReg_of_get Std.ExtDHashMap.get?_insert_self

theorem mstatus_cb (v : BitVec 64) (σ : SState) :
    long_csr_write_callback "mstatus" "mstatush" v σ = .ok () σ :=
  csr_name_write_callback_ok _ _ σ ⟨0x300#12, rfl⟩

theorem dirty_fd_context_eq {σ : SState} {m : BitVec 64} (hm : σ.regs.get? mstatus = some m) :
    dirty_fd_context () σ = .ok () { σ with regs := σ.regs.insert mstatus (mstDirty m) } := by
  simp only [dirty_fd_context, bind, EStateM.bind]
  sail_asserts
  simp only [readReg_of_get hm, writeReg_eq, readReg_insert_self, mstatus_cb, regs_insert_insert]
  rfl

/-- `fwrite` followed by marking the FP state dirty: the effect of Sail's `wF_bits`. -/
def fwriteD (r : BitVec 5) (v : BitVec 64) (m : BitVec 64) (σ : SState) : SState :=
  let σ1 := fwrite r v σ
  { σ1 with regs := σ1.regs.insert mstatus (mstDirty m) }

theorem fwrite_get_mstatus (r : BitVec 5) (v : BitVec 64) (σ : SState) :
    (fwrite r v σ).regs.get? mstatus = σ.regs.get? mstatus :=
  fwrite_get_of_ne v σ (fidx_ne_of_fnum rfl).symm

theorem wF_bits_eq' (r : BitVec 5) (v : BitVec 64) (σ : SState) :
    wF_bits (fregidx.Fregidx r) v σ = dirty_fd_context () (fwrite r v σ) := by
  obtain ⟨⟨n, hn⟩⟩ := r
  show wF (fregno.Fregno n) v σ = _
  iterate 32 (rcases n with _ | n
              · try simp only [Nat.zero_add, Nat.reduceAdd]
                simp only [wF, bind, EStateM.bind, hart_F, assert_true]
                rfl)
  omega

theorem wF_bits_eq {σ : SState} {m : BitVec 64} (hm : σ.regs.get? mstatus = some m) (r : BitVec 5)
    (v : BitVec 64) : wF_bits (fregidx.Fregidx r) v σ = .ok () (fwriteD r v m σ) := by
  rw [wF_bits_eq']
  exact dirty_fd_context_eq ((fwrite_get_mstatus r v σ).trans hm)

theorem wF_or_X_D_eq {σ : SState} {m : BitVec 64} (hm : σ.regs.get? mstatus = some m)
    (r : BitVec 5) (v : BitVec 64) :
    wF_or_X_D (fregidx.Fregidx r) v σ = .ok () (fwriteD r v m σ) := by
  simp only [wF_or_X_D, wF_D, bind, EStateM.bind]
  sail_asserts
  exact wF_bits_eq hm r v

theorem wF_or_X_S_eq {σ : SState} {m : BitVec 64} (hm : σ.regs.get? mstatus = some m)
    (r : BitVec 5) (v : BitVec 32) :
    wF_or_X_S (fregidx.Fregidx r) v σ = .ok () (fwriteD r (boxS v) m σ) := by
  simp only [wF_or_X_S, wF_S, bind, EStateM.bind]
  sail_asserts
  rw [← FPBits.nan_box_eq]; exact wF_bits_eq hm r _


/-! ## Relations, invariant and Sail's FP state updates -/


/-- The value of Sail's `fcsr` for user state `s`. -/
def fcsrOf (s : State) : BitVec 32 := 0#24 ++ s.frm ++ s.fflags

theorem fflags_fcsrOf (s : State) : _get_Fcsr_FFLAGS (fcsrOf s) = s.fflags := by
  simp only [_get_Fcsr_FFLAGS, fcsrOf, Sail.BitVec.extractLsb]; bv_decide

theorem frm_fcsrOf (s : State) : _get_Fcsr_FRM (fcsrOf s) = s.frm := by
  simp only [_get_Fcsr_FRM, fcsrOf, Sail.BitVec.extractLsb]; bv_decide

theorem fcsrOf_raise (s : State) (fl : BitVec 5) :
    Sail.BitVec.updateSubrange (fcsrOf s) 4 0 (s.fflags ||| fl) = fcsrOf (s.raise fl) := by
  simp only [fcsrOf, State.raise, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  bv_decide

theorem fflags_cb (v : BitVec 64) (σ : SState) : csr_name_write_callback "fflags" v σ = .ok () σ :=
  csr_name_write_callback_ok _ _ σ ⟨0x001#12, rfl⟩

theorem fcsr_cb (v : BitVec 64) (σ : SState) : csr_name_write_callback "fcsr" v σ = .ok () σ :=
  csr_name_write_callback_ok _ _ σ ⟨0x003#12, rfl⟩

/-- Sail state after `accrue_fflags fl`. -/
def accrueS (s : State) (fl : BitVec 5) (m : BitVec 64) (σ : SState) : SState :=
  let σ1 : SState := { σ with regs := σ.regs.insert fcsr (fcsrOf (s.raise fl)) }
  if s.fflags != s.fflags ||| fl then { σ1 with regs := σ1.regs.insert mstatus (mstDirty m) }
  else σ1

theorem accrue_fflags_eq {s : State} {σ : SState} {m : BitVec 64}
    (hc : σ.regs.get? fcsr = some (fcsrOf s)) (hm : σ.regs.get? mstatus = some m) (fl : BitVec 5) :
    accrue_fflags fl σ = .ok () (accrueS s fl m σ) := by
  have hm1 : ({ σ with regs := σ.regs.insert fcsr (fcsrOf (s.raise fl)) } : SState).regs.get? mstatus
      = some m := by
    rw [Std.ExtDHashMap.get?_insert]; simpa using hm
  simp only [accrue_fflags, bind, EStateM.bind, readReg_of_get hc, pure, EStateM.pure,
    fflags_fcsrOf, fflags_dirty_policy, fcsrOf_raise, writeReg_eq, accrueS]
  split
  · simp only [dirty_fd_context_if_present, bind, EStateM.bind]
    sail_asserts
    simp only [dirty_fd_context_eq hm1]
    rw [readReg_of_get (reg := fcsr) (v := fcsrOf (s.raise fl)) (by simp [Std.ExtDHashMap.get?_insert])]
    simp only [fflags_cb, fcsr_cb]
    rw [readReg_of_get (reg := fcsr) (v := fcsrOf (s.raise fl)) (by simp [Std.ExtDHashMap.get?_insert])]
  · simp only [EStateM.bind]
    rw [readReg_of_get (reg := fcsr) (v := fcsrOf (s.raise fl)) (by simp [Std.ExtDHashMap.get?_insert])]
    simp only [fflags_cb, fcsr_cb]
    rw [readReg_of_get (reg := fcsr) (v := fcsrOf (s.raise fl)) (by simp [Std.ExtDHashMap.get?_insert])]

/-! ## Rounding modes -/

/-- The Sail rounding mode encoded by an instruction's `rm` field (`none` for the reserved 5, 6,
which Sail's decoder rejects). -/
def rmSail (rm : BitVec 3) : Option rounding_mode :=
  match rm.toNat with
  | 0 => some .RM_RNE | 1 => some .RM_RTZ | 2 => some .RM_RDN | 3 => some .RM_RUP
  | 4 => some .RM_RMM | 7 => some .RM_DYN | _ => none

/-- The rounding mode with encoding `b` (for a static mode, `b ≤ 4`). -/
def rmOfBits (b : BitVec 3) : rounding_mode :=
  match b.toNat with
  | 0 => .RM_RNE | 1 => .RM_RTZ | 2 => .RM_RDN | 3 => .RM_RUP | 4 => .RM_RMM | _ => .RM_DYN

theorem encdec_rmOfBits {b : BitVec 3} (h : b.toNat ≤ 4) :
    encdec_rounding_mode_forwards (rmOfBits b) = b := by
  obtain ⟨⟨n, hn⟩⟩ := b
  iterate 5 (rcases n with _ | n; · rfl)
  simp [BitVec.toNat] at h

theorem resolveRm_le {s : State} {rm b : BitVec 3} (h : s.resolveRm rm = some b) :
    b.toNat ≤ 4 := by
  unfold State.resolveRm at h
  generalize (if rm = 7 then s.frm else rm) = c at h
  by_cases hc : c.toNat ≤ 4 <;> simp_all

theorem select_rm_dyn {s : State} {σ : SState} (hc : σ.regs.get? fcsr = some (fcsrOf s)) :
    select_instr_or_fcsr_rm .RM_DYN σ =
      .ok ((if s.frm.toNat ≤ 4 then some s.frm else none).map rmOfBits) σ := by
  simp only [select_instr_or_fcsr_rm, bind, EStateM.bind, readReg_of_get hc, pure,
    EStateM.pure, frm_fcsrOf]
  have hd : (rounding_mode.RM_DYN == rounding_mode.RM_DYN) = true := rfl
  simp only [hd, ↓reduceIte]
  simp only [EStateM.bind, readReg_of_get hc, EStateM.pure, frm_fcsrOf]
  generalize s.frm = f
  obtain ⟨⟨k, hk⟩⟩ := f
  iterate 8 (rcases k with _ | k; · rfl)
  omega

theorem select_rm {s : State} {σ : SState} (hc : σ.regs.get? fcsr = some (fcsrOf s))
    {rm : BitVec 3} {r : rounding_mode} (hr : rmSail rm = some r) :
    select_instr_or_fcsr_rm r σ = .ok ((s.resolveRm rm).map rmOfBits) σ := by
  simp only [State.resolveRm]
  obtain ⟨⟨n, hn⟩⟩ := rm
  iterate 8 (rcases n with _ | n
             · simp only [rmSail, BitVec.toNat] at hr
               first
               | (cases hr; rfl)
               | (cases hr; rw [select_rm_dyn hc]; rfl)
               | cases hr)
  omega

/-! ## Relations -/

/-- The floating-point part of the user state agrees with Sail: the 32 F registers, and `fcsr`
holds `frm` and `fflags` with its reserved upper bits zero. -/
structure RF (s : State) (σ : SState) : Prop where
  f : ∀ r, fread r σ = some (s.getF r)
  fcsr : σ.regs.get? fcsr = some (fcsrOf s)

/-- The FP unit is switched on: `mstatus.FS ≠ Off`. -/
structure FSOn (σ : SState) : Prop where
  mstatus : ∃ m, σ.regs.get? mstatus = some m ∧ _get_Mstatus_FS m ≠ 0

/-- The FP environment: `mstatus.FS ≠ Off`, and `misa.F = misa.D = 1`. (The `execute` clauses of
the FP instructions do not test these: Sail's decoder does. `misa.F` and `FS` are needed by the
access checks of the `fflags`/`frm`/`fcsr` CSRs.) -/
structure FPEnv (σ : SState) : Prop where
  mstatus : ∃ m, σ.regs.get? mstatus = some m ∧ _get_Mstatus_FS m ≠ 0
  misa : ∃ m, σ.regs.get? misa = some m ∧ _get_Misa_F m = 1#1 ∧ _get_Misa_D m = 1#1

theorem FPEnv.toFSOn {σ : SState} (h : FPEnv σ) : FSOn σ := ⟨h.mstatus⟩

/-- `σ'` agrees with `σ` on every register except `x1..x31`, `f0..f31`, `PC`, `nextPC`, `fcsr` and
`mstatus`. -/
def SameCfgFP (σ σ' : SState) : Prop :=
  ∀ reg, xnum reg = 0 → fnum reg = 0 → reg ≠ PC → reg ≠ nextPC → reg ≠ fcsr → reg ≠ mstatus →
    σ'.regs.get? reg = σ.regs.get? reg

theorem SameCfgFP.trans {σ σ1 σ2 : SState} (h1 : SameCfgFP σ σ1) (h2 : SameCfgFP σ1 σ2) :
    SameCfgFP σ σ2 := fun reg a b c d e f => (h2 reg a b c d e f).trans (h1 reg a b c d e f)

theorem SameCfg.toFP {σ σ' : SState} (h : SameCfg σ σ') : SameCfgFP σ σ' :=
  fun reg a _ c d _ _ => h reg a c d

theorem Env.frameFP {σ σ' : SState} (h : Env σ) (hf : SameCfgFP σ σ') : Env σ' where
  priv := by rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact h.priv
  misa := by rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact h.misa
  seccfg := by rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact h.seccfg

/-! ### The user-side state updates -/

theorem State.getF_setX (s : State) (r r' : BitVec 5) (v : BitVec 64) :
    (s.setX r v).getF r' = s.getF r' := by unfold State.setX; split <;> rfl
theorem State.fflags_setX (s : State) (r : BitVec 5) (v : BitVec 64) :
    (s.setX r v).fflags = s.fflags := by unfold State.setX; split <;> rfl
theorem State.frm_setX (s : State) (r : BitVec 5) (v : BitVec 64) :
    (s.setX r v).frm = s.frm := by unfold State.setX; split <;> rfl
theorem State.pc_setX (s : State) (r : BitVec 5) (v : BitVec 64) :
    (s.setX r v).pc = s.pc := by unfold State.setX; split <;> rfl
theorem State.mem_setX (s : State) (r : BitVec 5) (v : BitVec 64) :
    (s.setX r v).mem = s.mem := by unfold State.setX; split <;> rfl
theorem State.getF_setF (s : State) (r r' : BitVec 5) (v : BitVec 64) :
    (s.setF r v).getF r' = if r' = r then v else s.getF r' := by
  simp only [State.setF, State.getF]
  rw [Vector.getElem_set]
  split <;> split <;> simp_all [BitVec.toNat_eq]
theorem State.getX_setF (s : State) (r r' : BitVec 5) (v : BitVec 64) :
    (s.setF r v).getX r' = s.getX r' := rfl
theorem State.getX_raise (s : State) (fl : BitVec 5) (r : BitVec 5) :
    (s.raise fl).getX r = s.getX r := rfl

theorem fcsrOf_setX (s : State) (r : BitVec 5) (v : BitVec 64) :
    fcsrOf (s.setX r v) = fcsrOf s := by simp [fcsrOf, State.fflags_setX, State.frm_setX]

/-! ### Preservation by Sail's register updates -/

theorem xread_fwrite (r r' : BitVec 5) (v : BitVec 64) (σ : SState) :
    xread r (fwrite r' v σ) = xread r σ := by
  by_cases h0 : r = 0
  · subst h0; rfl
  apply xread_congr
  rintro _ rfl
  exact fwrite_get_of_ne v σ (xidx_ne_of_xnum h0 (xnum_fidx r'))

theorem fread_xwrite (r r' : BitVec 5) (v : BitVec 64) (σ : SState) :
    fread r (xwrite r' v σ) = fread r σ := by
  apply fread_congr
  rintro _ rfl
  by_cases h0 : r' = 0
  · subst h0; rfl
  exact xwrite_get_of_ne v σ (fun h => xidx_ne_of_xnum h0 (xnum_fidx r) h.symm)

/-- `mstatus` is unchanged or only marked FP-dirty (`FS := Dirty`, `SD := 1`); stable under
composition because `mstDirty` is idempotent. -/
def MstStep (σ0 σ : SState) : Prop :=
  ∀ m0, σ0.regs.get? mstatus = some m0 →
    σ.regs.get? mstatus = some m0 ∨ σ.regs.get? mstatus = some (mstDirty m0)

theorem MstStep.refl (σ : SState) : MstStep σ σ := fun _ h => Or.inl h

theorem MstStep.of_eq {σ0 σ σ' : SState} (h : MstStep σ0 σ)
    (he : σ'.regs.get? mstatus = σ.regs.get? mstatus) : MstStep σ0 σ' := by
  intro m0 h0; rw [he]; exact h m0 h0

theorem MstStep.trans {σ0 σ1 σ2 : SState} (h1 : MstStep σ0 σ1) (h2 : MstStep σ1 σ2) :
    MstStep σ0 σ2 := by
  intro m0 h0
  rcases h1 m0 h0 with h | h
  · exact h2 m0 h
  · rcases h2 _ h with h' | h'
    · exact Or.inr h'
    · rw [mstDirty_idem] at h'; exact Or.inr h'

/-- Marking dirty the current `mstatus` value `m` keeps `MstStep`. -/
theorem MstStep.dirty {σ0 σ : SState} {m : BitVec 64} (h : MstStep σ0 σ)
    (hm : σ.regs.get? mstatus = some m) :
    MstStep σ0 { σ with regs := σ.regs.insert mstatus (mstDirty m) } := by
  intro m0 h0
  refine Or.inr ?_
  rw [Std.ExtDHashMap.get?_insert_self]
  rcases h m0 h0 with h' | h' <;> rw [hm] at h' <;> cases h'
  · rfl
  · rw [mstDirty_idem]

/-- The relation maintained through the body of an FP instruction, started in `σ0`. -/
structure FInv (s : State) (σ0 σ : SState) : Prop where
  x : R s σ
  f : RF s σ
  env : FSOn σ
  cfg : SameCfgFP σ0 σ
  mem : σ.mem = σ0.mem
  npc : σ.regs.get? nextPC = σ0.regs.get? nextPC
  mst : MstStep σ0 σ

theorem FInv.start {s : State} {σ : SState} (h : R s σ) (hf : RF s σ) (he : FPEnv σ) :
    FInv s σ σ := ⟨h, hf, he.toFSOn, fun _ _ _ _ _ _ _ => rfl, rfl, rfl, MstStep.refl σ⟩

theorem FInv.xwrite {s : State} {σ0 σ : SState} (h : FInv s σ0 σ) (r : BitVec 5) (v : BitVec 64) :
    FInv (s.setX r v) σ0 (xwrite r v σ) where
  x := h.x.setX r v
  f := ⟨fun r' => by rw [fread_xwrite, State.getF_setX]; exact h.f.f r',
    by rw [fcsrOf_setX]; by_cases h0 : r = 0
       · subst h0; exact h.f.fcsr
       · rw [xwrite_get_of_ne v σ (xidx_ne_of_xnum h0 rfl).symm]; exact h.f.fcsr⟩
  env := by
    obtain ⟨m, hm, hfs⟩ := h.env.mstatus
    refine ⟨m, ?_, hfs⟩
    by_cases h0 : r = 0
    · subst h0; exact hm
    · rw [xwrite_get_of_ne v σ (xidx_ne_of_xnum h0 rfl).symm]; exact hm
  cfg := h.cfg.trans fun reg a _ c d _ _ => SameCfg.xwrite r v σ reg a c d
  mem := (xwrite_mem r v σ).trans h.mem
  npc := (xwrite_get_nextPC r v σ).trans h.npc
  mst := h.mst.of_eq (by
    by_cases h0 : r = 0
    · subst h0; rfl
    · exact xwrite_get_of_ne v σ (xidx_ne_of_xnum h0 rfl).symm)

theorem get_insert_ne {σ : SState} {reg reg' : Register} (h : reg' ≠ reg) (v : RegisterType reg) :
    (σ.regs.insert reg v).get? reg' = σ.regs.get? reg' := by
  rw [Std.ExtDHashMap.get?_insert]; simp [Ne.symm h]

theorem get_insert_self' {σ : SState} {reg : Register} (v : RegisterType reg) :
    (σ.regs.insert reg v).get? reg = some v := Std.ExtDHashMap.get?_insert_self

/-- Inserting `mstatus := mstDirty m` keeps everything but `mstatus`, and `FS ≠ Off`. -/
theorem FInv.dirty {s : State} {σ0 σ : SState} (h : FInv s σ0 σ) {m : BitVec 64}
    (hm : σ.regs.get? mstatus = some m) :
    FInv s σ0 { σ with regs := σ.regs.insert mstatus (mstDirty m) } where
  mst := h.mst.dirty hm
  x := h.x.insert_other rfl (by decide) _
  f := ⟨fun r => by rw [fread_insert_other rfl]; exact h.f.f r,
    by rw [get_insert_ne (by decide)]; exact h.f.fcsr⟩
  env := ⟨mstDirty m, get_insert_self' _, mstDirty_FS m⟩
  cfg := h.cfg.trans fun reg _ _ _ _ _ hm => get_insert_ne hm _
  mem := h.mem
  npc := by rw [get_insert_ne (by decide)]; exact h.npc

theorem FInv.fwriteD {s : State} {σ0 σ : SState} (h : FInv s σ0 σ) (r : BitVec 5) (v : BitVec 64)
    {m : BitVec 64} (hm : σ.regs.get? mstatus = some m) :
    FInv (s.setF r v) σ0 (fwriteD r v m σ) := by
  have h1 : FInv (s.setF r v) σ0 (fwrite r v σ) := {
    x := ⟨fun r' => by rw [xread_fwrite, State.getX_setF]; exact h.x.x r',
      by rw [fwrite_get_of_ne v σ (fidx_ne_of_fnum rfl).symm]; exact h.x.pc⟩
    f := ⟨fun r' => by
        rw [fread_fwrite, State.getF_setF]
        split
        · rfl
        · exact h.f.f r',
      by rw [fwrite_get_of_ne v σ (fidx_ne_of_fnum rfl).symm]; exact h.f.fcsr⟩
    env := by
      obtain ⟨m, hm, hfs⟩ := h.env.mstatus
      exact ⟨m, (fwrite_get_mstatus r v σ).trans hm, hfs⟩
    cfg := h.cfg.trans fun reg _ hf _ _ _ _ => fwrite_get_of_ne v σ (fidx_ne_of_fnum hf).symm
    mem := by
      rw [← h.mem]
      obtain ⟨⟨n, hn⟩⟩ := r
      iterate 32 (rcases n with _ | n; · rfl)
      omega
    npc := by rw [fwrite_get_of_ne v σ (fidx_ne_of_fnum rfl).symm]; exact h.npc
    mst := h.mst.of_eq (fwrite_get_mstatus r v σ) }
  exact h1.dirty ((fwrite_get_mstatus r v σ).trans hm)

theorem FInv.accrue {s : State} {σ0 σ : SState} (h : FInv s σ0 σ) (fl : BitVec 5) {m : BitVec 64}
    (hm : σ.regs.get? mstatus = some m) :
    FInv (s.raise fl) σ0 (accrueS s fl m σ) := by
  have h1 : FInv (s.raise fl) σ0 { σ with regs := σ.regs.insert fcsr (fcsrOf (s.raise fl)) } := {
    x := ⟨fun r => by rw [xread_insert_other r rfl]; exact h.x.x r,
      by rw [get_insert_ne (by decide)]; exact h.x.pc⟩
    f := ⟨fun r => by rw [fread_insert_other rfl]; exact h.f.f r, get_insert_self' _⟩
    env := by
      obtain ⟨m, hm, hfs⟩ := h.env.mstatus
      exact ⟨m, by rw [get_insert_ne (by decide)]; exact hm, hfs⟩
    cfg := h.cfg.trans fun reg _ _ _ _ hc _ => get_insert_ne hc _
    mem := h.mem
    npc := by rw [get_insert_ne (by decide)]; exact h.npc
    mst := h.mst.of_eq (get_insert_ne (by decide) _) }
  unfold accrueS
  split
  · exact h1.dirty (by rw [get_insert_ne (by decide)]; exact hm)
  · exact h1

set_option hygiene false in
/-- Unfold Sail's names for the floating-point primitives (`RiscvExtras`, which after
`deaxiomatize_sail.py --shared` are the `SoftFloat.Sail` functions). -/
macro "sf_unfold" : tactic => `(tactic| simp only [_root_.riscv_f32Add, _root_.riscv_f32Sub, _root_.riscv_f32Mul, _root_.riscv_f32Div, _root_.riscv_f64Add, _root_.riscv_f64Sub, _root_.riscv_f64Mul, _root_.riscv_f64Div, _root_.riscv_f32MulAdd, _root_.riscv_f64MulAdd, _root_.riscv_f32Sqrt, _root_.riscv_f64Sqrt, _root_.riscv_f32ToI32, _root_.riscv_f32ToUi32, _root_.riscv_i32ToF32, _root_.riscv_ui32ToF32, _root_.riscv_f32ToI64, _root_.riscv_f32ToUi64, _root_.riscv_i64ToF32, _root_.riscv_ui64ToF32, _root_.riscv_f64ToI32, _root_.riscv_f64ToUi32, _root_.riscv_i32ToF64, _root_.riscv_ui32ToF64, _root_.riscv_f64ToI64, _root_.riscv_f64ToUi64, _root_.riscv_i64ToF64, _root_.riscv_ui64ToF64, _root_.riscv_f32ToF64, _root_.riscv_f64ToF32, _root_.riscv_f32Lt, _root_.riscv_f32Le, _root_.riscv_f32Eq, _root_.riscv_f64Lt, _root_.riscv_f64Le, _root_.riscv_f64Eq])

/-! ## Execute-phase specifications -/

/-- `execute ins` refines the user-model update `g` of an FP instruction: when `g s = none` (an
illegal dynamic rounding mode) Sail reports an illegal instruction without changing state; otherwise
it retires in a state related to `g s`. -/
def FPStep (ins : instruction) (g : State → Option State) : Prop :=
  ∀ s σ, R s σ → RF s σ → FPEnv σ →
    match g s with
    | none => execute ins σ = .ok (.Illegal_Instruction ()) σ
    | some s' => ∃ σ', execute ins σ = .ok RETIRE_SUCCESS σ' ∧ FInv s' σ σ'

/-- `FPStep` with the machine-mode environment `Env` also available (needed by the CSR checks). -/
def FPStepE (ins : instruction) (g : State → Option State) : Prop :=
  ∀ s σ, R s σ → RF s σ → Env σ → FPEnv σ →
    match g s with
    | none => execute ins σ = .ok (.Illegal_Instruction ()) σ
    | some s' => ∃ σ', execute ins σ = .ok RETIRE_SUCCESS σ' ∧ FInv s' σ σ'

theorem FPStep.toE {ins : instruction} {g : State → Option State} (h : FPStep ins g) :
    FPStepE ins g := fun s σ hr hf _ hfe => h s σ hr hf hfe

abbrev fr (r : Reg) : fregidx := fregidx.Fregidx r

def fbinDToSail : FBinOp → f_bin_rm_op_D
  | .add => .FADD_D | .sub => .FSUB_D | .mul => .FMUL_D | .div => .FDIV_D

theorem fbinD_step (op : FBinOp) (rd rs1 rs2 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_BIN_RM_TYPE_D (fr rs2, fr rs1, r, fr rd, fbinDToSail op))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fbinop op .d b (s.getF rs1) (s.getF rs2))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    delta execute; dsimp only
    simp only [execute_F_BIN_RM_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
      rF_or_X_D_of (hf.f rs2), select_rm hf.fcsr hr, hres, Option.map, pure, EStateM.pure]
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fbinop op .d b (s.getF rs1) (s.getF rs2) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    delta execute; dsimp only
    simp only [execute_F_BIN_RM_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
      rF_or_X_D_of (hf.f rs2), select_rm hf.fcsr hr, hres, Option.map, pure, EStateM.pure, hb]
    cases op <;> simp only [fbinop] at hp <;>
      (simp only [fbinDToSail]; sf_unfold
       simp only [hp, accrue_fflags_eq hf.fcsr hm, wF_or_X_D_eq hm'])

theorem negate_D_eq (x : BitVec 64) : negate_D x = negD x := by
  simp only [negate_D, fsplit_D, fmake_D, negD, Sail.BitVec.extractLsb, BEq.beq, decide_eq_true_eq]
  split <;> bv_decide

theorem negate_S_eq (x : BitVec 32) : negate_S x = negS x := by
  simp only [negate_S, fsplit_S, fmake_S, negS, Sail.BitVec.extractLsb, BEq.beq, decide_eq_true_eq]
  split <;> bv_decide

theorem xlen_ge64 : (LeanRV64D.Functions.xlen ≥b 64) = true := by decide
theorem xlen_ge64' : (LeanRV64D.Defs.xlen ≥b 64) = true := by decide

theorem sign_extend_64 (v : BitVec 64) : (sign_extend (m := 64) v : BitVec 64) = v := by
  simp [sign_extend, Sail.BitVec.signExtend]

theorem sign_extend_32 (v : BitVec 32) :
    (sign_extend (m := 64) v : BitVec 64) = v.signExtend 64 := by
  simp [sign_extend, Sail.BitVec.signExtend]

theorem extractLsb_31 (v : BitVec 64) : Sail.BitVec.extractLsb v 31 0 = v.extractLsb' 0 32 := rfl
theorem extractLsb_63 (v : BitVec 64) : Sail.BitVec.extractLsb v 63 0 = v := by
  simp [Sail.BitVec.extractLsb]; bv_decide

def fbinSToSail : FBinOp → f_bin_rm_op_S
  | .add => .FADD_S | .sub => .FSUB_S | .mul => .FMUL_S | .div => .FDIV_S

theorem fbinS_step (op : FBinOp) (rd rs1 rs2 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_BIN_RM_TYPE_S (fr rs2, fr rs1, r, fr rd, fbinSToSail op))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fbinop op .s b (s.getF rs1) (s.getF rs2))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    delta execute; dsimp only
    simp only [execute_F_BIN_RM_TYPE_S, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
      rF_or_X_S_of (hf.f rs2), select_rm hf.fcsr hr, hres, Option.map, pure, EStateM.pure]
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fbinop op .s b (s.getF rs1) (s.getF rs2) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    delta execute; dsimp only
    simp only [execute_F_BIN_RM_TYPE_S, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
      rF_or_X_S_of (hf.f rs2), select_rm hf.fcsr hr, hres, Option.map, pure, EStateM.pure, hb]
    cases op <;> simp only [fbinop, liftS, Prod.mk.injEq] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;>
      (simp only [fbinSToSail]; sf_unfold
       simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_S_eq hm'])

def fmaDToSail : FmaOp → f_madd_op_D
  | .fmadd => .FMADD_D | .fmsub => .FMSUB_D | .fnmsub => .FNMSUB_D | .fnmadd => .FNMADD_D

def fmaSToSail : FmaOp → f_madd_op_S
  | .fmadd => .FMADD_S | .fmsub => .FMSUB_S | .fnmsub => .FNMSUB_S | .fnmadd => .FNMADD_S

theorem fmaD_step (op : FmaOp) (rd rs1 rs2 rs3 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_MADD_TYPE_D (fr rs3, fr rs2, fr rs1, r, fr rd, fmaDToSail op))
      (fun s => (s.resolveRm rm).map fun b =>
        s.fpResult rd (fmaop op .d b (s.getF rs1) (s.getF rs2) (s.getF rs3))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    delta execute; dsimp only
    simp only [execute_F_MADD_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
      rF_or_X_D_of (hf.f rs2), rF_or_X_D_of (hf.f rs3), select_rm hf.fcsr hr, hres, Option.map,
      pure, EStateM.pure]
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fmaop op .d b (s.getF rs1) (s.getF rs2) (s.getF rs3) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    delta execute; dsimp only
    simp only [execute_F_MADD_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
      rF_or_X_D_of (hf.f rs2), rF_or_X_D_of (hf.f rs3), select_rm hf.fcsr hr, hres, Option.map,
      pure, EStateM.pure, hb]
    cases op <;> simp only [fmaop] at hp <;>
      (simp only [fmaDToSail, negate_D_eq]; sf_unfold
       simp only [hp, accrue_fflags_eq hf.fcsr hm, wF_or_X_D_eq hm'])

theorem fmaS_step (op : FmaOp) (rd rs1 rs2 rs3 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_MADD_TYPE_S (fr rs3, fr rs2, fr rs1, r, fr rd, fmaSToSail op))
      (fun s => (s.resolveRm rm).map fun b =>
        s.fpResult rd (fmaop op .s b (s.getF rs1) (s.getF rs2) (s.getF rs3))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    delta execute; dsimp only
    simp only [execute_F_MADD_TYPE_S, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
      rF_or_X_S_of (hf.f rs2), rF_or_X_S_of (hf.f rs3), select_rm hf.fcsr hr, hres, Option.map,
      pure, EStateM.pure]
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fmaop op .s b (s.getF rs1) (s.getF rs2) (s.getF rs3) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    delta execute; dsimp only
    simp only [execute_F_MADD_TYPE_S, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
      rF_or_X_S_of (hf.f rs2), rF_or_X_S_of (hf.f rs3), select_rm hf.fcsr hr, hres, Option.map,
      pure, EStateM.pure, hb]
    cases op <;> simp only [fmaop, liftS, Prod.mk.injEq] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;>
      (simp only [fmaSToSail, negate_S_eq]; sf_unfold
       simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_S_eq hm'])

def fxDToSail : Bool → Bool → f_un_rm_fx_op_D
  | true, false => .FCVT_W_D | false, false => .FCVT_WU_D
  | true, true => .FCVT_L_D | false, true => .FCVT_LU_D

def fxSToSail : Bool → Bool → f_un_rm_fx_op_S
  | true, false => .FCVT_W_S | false, false => .FCVT_WU_S
  | true, true => .FCVT_L_S | false, true => .FCVT_LU_S

def xfDToSail : Bool → Bool → f_un_rm_xf_op_D
  | true, false => .FCVT_D_W | false, false => .FCVT_D_WU
  | true, true => .FCVT_D_L | false, true => .FCVT_D_LU

def xfSToSail : Bool → Bool → f_un_rm_xf_op_S
  | true, false => .FCVT_S_W | false, false => .FCVT_S_WU
  | true, true => .FCVT_S_L | false, true => .FCVT_S_LU

theorem fsqrtD_step (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_FF_TYPE_D (fr rs1, r, fr rd, .FSQRT_D))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fsqrtop .d b (s.getF rs1))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fsqrtop .d b (s.getF rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    
    (simp only [fsqrtop] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_D_eq hm'])

theorem fsqrtS_step (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_FF_TYPE_S (fr rs1, r, fr rd, .FSQRT_S))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fsqrtop .s b (s.getF rs1))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_S, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fsqrtop .s b (s.getF rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    
    (simp only [fsqrtop, liftS] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_S, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_S_eq hm'])

theorem fcvtSD_step (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_FF_TYPE_D (fr rs1, r, fr rd, .FCVT_S_D))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fcvtFFop .s .d b (s.getF rs1))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fcvtFFop .s .d b (s.getF rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    
    (simp only [fcvtFFop, liftS] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_S_eq hm'])

theorem fcvtDS_step (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_FF_TYPE_D (fr rs1, r, fr rd, .FCVT_D_S))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fcvtFFop .d .s b (s.getF rs1))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_D, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fcvtFFop .d .s b (s.getF rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    
    (simp only [fcvtFFop] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_FF_TYPE_D, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_D_eq hm'])

theorem fcvtToIntD_step (signed long : Bool) (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_FX_TYPE_D (fr rs1, r, rr rd, fxDToSail signed long))
      (fun s => (s.resolveRm rm).map fun b => (s.raise (fcvtToIntop .d signed long b (s.getF rs1)).1).setX rd (fcvtToIntop .d signed long b (s.getF rs1)).2) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    cases signed <;> cases long <;>
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_FX_TYPE_D, fxDToSail, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true, xlen_ge64])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fcvtToIntop .d signed long b (s.getF rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.xwrite rd v⟩
    cases signed <;> cases long <;>
    (simp only [fcvtToIntop] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_FX_TYPE_D, fxDToSail, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true, xlen_ge64]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wX_bits_eq, sign_extend_32, sign_extend_64])

theorem fcvtToIntS_step (signed long : Bool) (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_FX_TYPE_S (fr rs1, r, rr rd, fxSToSail signed long))
      (fun s => (s.resolveRm rm).map fun b => (s.raise (fcvtToIntop .s signed long b (s.getF rs1)).1).setX rd (fcvtToIntop .s signed long b (s.getF rs1)).2) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    cases signed <;> cases long <;>
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_FX_TYPE_S, fxSToSail, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true, xlen_ge64])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fcvtToIntop .s signed long b (s.getF rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.xwrite rd v⟩
    cases signed <;> cases long <;>
    (simp only [fcvtToIntop] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_FX_TYPE_S, fxSToSail, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1), select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true, xlen_ge64]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wX_bits_eq, sign_extend_32, sign_extend_64])

theorem fcvtOfIntD_step (signed long : Bool) (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_XF_TYPE_D (rr rs1, r, fr rd, xfDToSail signed long))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fcvtOfIntop .d signed long b (s.getX rs1))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    cases signed <;> cases long <;>
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_XF_TYPE_D, xfDToSail, bind, EStateM.bind, h.rX rs1, select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true, xlen_ge64, extractLsb_31, extractLsb_63])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fcvtOfIntop .d signed long b (s.getX rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    cases signed <;> cases long <;>
    (simp only [fcvtOfIntop, liftS] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_XF_TYPE_D, xfDToSail, bind, EStateM.bind, h.rX rs1, select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true, xlen_ge64, extractLsb_31, extractLsb_63]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_D_eq hm'])

theorem fcvtOfIntS_step (signed long : Bool) (rd rs1 : Reg) {rm : BitVec 3} {r : rounding_mode}
    (hr : rmSail rm = some r) :
    FPStep (.F_UN_RM_XF_TYPE_S (rr rs1, r, fr rd, xfSToSail signed long))
      (fun s => (s.resolveRm rm).map fun b => s.fpResult rd (fcvtOfIntop .s signed long b (s.getX rs1))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  cases hres : s.resolveRm rm with
  | none =>
    cases signed <;> cases long <;>
    (delta execute; dsimp only
     simp only [execute_F_UN_RM_XF_TYPE_S, xfSToSail, bind, EStateM.bind, h.rX rs1, select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, assert_true, xlen_ge64, extractLsb_31, extractLsb_63])
  | some b =>
    simp only [hres, Option.map]
    have hb := encdec_rmOfBits (resolveRm_le hres)
    generalize hp : fcvtOfIntop .s signed long b (s.getX rs1) = p
    obtain ⟨fl, v⟩ := p
    have I1 := I0.accrue fl hm
    obtain ⟨m', hm', _⟩ := I1.env.mstatus
    refine ⟨_, ?_, I1.fwriteD rd v hm'⟩
    cases signed <;> cases long <;>
    (simp only [fcvtOfIntop, liftS] at hp
     have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
     dsimp only at h1 h2; subst h1 h2
     delta execute; dsimp only
     simp only [execute_F_UN_RM_XF_TYPE_S, xfSToSail, bind, EStateM.bind, h.rX rs1, select_rm hf.fcsr hr, hres, Option.map, pure,
       EStateM.pure, hb, assert_true, xlen_ge64, extractLsb_31, extractLsb_63]
     sf_unfold
     simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_S_eq hm'])

/-! ### Instructions without a rounding mode -/

def sgnjDToSail : SgnOp → f_bin_f_op_D
  | .sgnj => .FSGNJ_D | .sgnjn => .FSGNJN_D | .sgnjx => .FSGNJX_D

def sgnjSToSail : SgnOp → f_bin_op_f_S
  | .sgnj => .FSGNJ_S | .sgnjn => .FSGNJN_S | .sgnjx => .FSGNJX_S

theorem sgnjD_eq (op : SgnOp) (a b : BitVec 64) : fsgnjop op .d a b =
    (match op with
     | .sgnj => (Sail.BitVec.extractLsb b 63 63 +++
          (Sail.BitVec.extractLsb a 62 52 +++ Sail.BitVec.extractLsb a 51 0) : BitVec 64)
     | .sgnjn => (1#1 ^^^ Sail.BitVec.extractLsb b 63 63) +++
          (Sail.BitVec.extractLsb a 62 52 +++ Sail.BitVec.extractLsb a 51 0)
     | .sgnjx => (Sail.BitVec.extractLsb a 63 63 ^^^ Sail.BitVec.extractLsb b 63 63) +++
          (Sail.BitVec.extractLsb a 62 52 +++ Sail.BitVec.extractLsb a 51 0)) := by
  cases op <;>
  · simp only [fsgnjop, sgnj, Sail.BitVec.extractLsb, BitVec.extractLsb]
    bv_decide

theorem sgnjS_eq (op : SgnOp) (a b : BitVec 32) : sgnj op a b =
    (match op with
     | .sgnj => (Sail.BitVec.extractLsb b 31 31 +++
          (Sail.BitVec.extractLsb a 30 23 +++ Sail.BitVec.extractLsb a 22 0) : BitVec 32)
     | .sgnjn => (1#1 ^^^ Sail.BitVec.extractLsb b 31 31) +++
          (Sail.BitVec.extractLsb a 30 23 +++ Sail.BitVec.extractLsb a 22 0)
     | .sgnjx => (Sail.BitVec.extractLsb a 31 31 ^^^ Sail.BitVec.extractLsb b 31 31) +++
          (Sail.BitVec.extractLsb a 30 23 +++ Sail.BitVec.extractLsb a 22 0)) := by
  cases op <;>
  · simp only [sgnj, Sail.BitVec.extractLsb, BitVec.extractLsb]
    bv_decide

theorem fsgnjD_step (op : SgnOp) (rd rs1 rs2 : Reg) :
    FPStep (.F_BIN_F_TYPE_D (fr rs2, fr rs1, fr rd, sgnjDToSail op))
      (fun s => some (s.setF rd (fsgnjop op .d (s.getF rs1) (s.getF rs2)))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  refine ⟨_, ?_, I0.fwriteD rd _ hm⟩
  cases op <;>
  · delta execute; dsimp only
    simp only [execute_F_BIN_F_TYPE_D, sgnjDToSail, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
      rF_or_X_D_of (hf.f rs2), pure, EStateM.pure, wF_or_X_D_eq hm, fsplit_D, fmake_D, sgnjD_eq]

theorem fsgnjS_step (op : SgnOp) (rd rs1 rs2 : Reg) :
    FPStep (.F_BIN_TYPE_F_S (fr rs2, fr rs1, fr rd, sgnjSToSail op))
      (fun s => some (s.setF rd (fsgnjop op .s (s.getF rs1) (s.getF rs2)))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  refine ⟨_, ?_, I0.fwriteD rd _ hm⟩
  cases op <;>
  · delta execute; dsimp only
    simp only [execute_F_BIN_TYPE_F_S, sgnjSToSail, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
      rF_or_X_S_of (hf.f rs2), pure, EStateM.pure, wF_or_X_S_eq hm, fsplit_S, fmake_S, fsgnjop,
      sgnjS_eq]

def minmaxDToSail : Bool → f_bin_f_op_D
  | false => .FMIN_D | true => .FMAX_D

def minmaxSToSail : Bool → f_bin_op_f_S
  | false => .FMIN_S | true => .FMAX_S

theorem fminmaxD_step (isMax : Bool) (rd rs1 rs2 : Reg) :
    FPStep (.F_BIN_F_TYPE_D (fr rs2, fr rs1, fr rd, minmaxDToSail isMax))
      (fun s => some (s.fpResult rd (fminmaxop isMax .d (s.getF rs1) (s.getF rs2)))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  dsimp only
  rw [FPBits.fminmaxop_d]
  have I1 := I0.accrue (FPBits.sailMinMaxD isMax (s.getF rs1) (s.getF rs2)).1 hm
  obtain ⟨m', hm', _⟩ := I1.env.mstatus
  refine ⟨_, ?_, I1.fwriteD rd _ hm'⟩
  cases isMax <;>
  · delta execute; dsimp only
    simp only [execute_F_BIN_F_TYPE_D, minmaxDToSail, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
      rF_or_X_D_of (hf.f rs2), pure, EStateM.pure]
    simp only [FPBits.sailMinMaxD, Bool.false_eq_true, if_false, if_true] at hm' ⊢
    simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_D_eq hm']

theorem fminmaxS_step (isMax : Bool) (rd rs1 rs2 : Reg) :
    FPStep (.F_BIN_TYPE_F_S (fr rs2, fr rs1, fr rd, minmaxSToSail isMax))
      (fun s => some (s.fpResult rd (fminmaxop isMax .s (s.getF rs1) (s.getF rs2)))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  dsimp only
  rw [FPBits.fminmaxop_s]
  have I1 := I0.accrue (FPBits.sailMinMaxS isMax (unboxS (s.getF rs1)) (unboxS (s.getF rs2))).1 hm
  obtain ⟨m', hm', _⟩ := I1.env.mstatus
  refine ⟨_, ?_, I1.fwriteD rd _ hm'⟩
  cases isMax <;>
  · delta execute; dsimp only
    simp only [execute_F_BIN_TYPE_F_S, minmaxSToSail, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
      rF_or_X_S_of (hf.f rs2), pure, EStateM.pure]
    simp only [FPBits.sailMinMaxS, Bool.false_eq_true, if_false, if_true] at hm' ⊢
    simp only [accrue_fflags_eq hf.fcsr hm, wF_or_X_S_eq hm']

def cmpDToSail : FCmpOp → f_bin_x_op_D
  | .feq => .FEQ_D | .flt => .FLT_D | .fle => .FLE_D

def cmpSToSail : FCmpOp → f_bin_op_x_S
  | .feq => .FEQ_S | .flt => .FLT_S | .fle => .FLE_S

theorem zero_extend_bool (c : Bool) :
    (zero_extend (m := 64) (bool_to_bit c) : BitVec 64) = (BitVec.ofBool c).setWidth 64 := by
  cases c <;> rfl

theorem fcmpD_step (op : FCmpOp) (rd rs1 rs2 : Reg) :
    FPStep (.F_BIN_X_TYPE_D (fr rs2, fr rs1, rr rd, cmpDToSail op))
      (fun s => some ((s.raise (fcmpop op .d (s.getF rs1) (s.getF rs2)).1).setX rd
        ((BitVec.ofBool (fcmpop op .d (s.getF rs1) (s.getF rs2)).2).setWidth 64))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  dsimp only
  generalize hp : fcmpop op .d (s.getF rs1) (s.getF rs2) = p
  obtain ⟨fl, c⟩ := p
  refine ⟨_, ?_, (I0.accrue fl hm).xwrite rd _⟩
  cases op <;>
  · simp only [fcmpop] at hp
    have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
    dsimp only at h1 h2; subst h1 h2
    delta execute; dsimp only
    simp only [execute_F_BIN_X_TYPE_D, cmpDToSail, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
      rF_or_X_D_of (hf.f rs2), pure, EStateM.pure]
    sf_unfold
    simp only [accrue_fflags_eq hf.fcsr hm, wX_bits_eq, zero_extend_bool]

theorem fcmpS_step (op : FCmpOp) (rd rs1 rs2 : Reg) :
    FPStep (.F_BIN_TYPE_X_S (fr rs2, fr rs1, rr rd, cmpSToSail op))
      (fun s => some ((s.raise (fcmpop op .s (s.getF rs1) (s.getF rs2)).1).setX rd
        ((BitVec.ofBool (fcmpop op .s (s.getF rs1) (s.getF rs2)).2).setWidth 64))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  have I0 := FInv.start h hf he
  dsimp only
  generalize hp : fcmpop op .s (s.getF rs1) (s.getF rs2) = p
  obtain ⟨fl, c⟩ := p
  refine ⟨_, ?_, (I0.accrue fl hm).xwrite rd _⟩
  cases op <;>
  · simp only [fcmpop] at hp
    have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
    dsimp only at h1 h2; subst h1 h2
    delta execute; dsimp only
    simp only [execute_F_BIN_TYPE_X_S, cmpSToSail, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
      rF_or_X_S_of (hf.f rs2), pure, EStateM.pure]
    sf_unfold
    simp only [accrue_fflags_eq hf.fcsr hm, wX_bits_eq, zero_extend_bool]

theorem fclassD_step (rd rs1 : Reg) :
    FPStep (.F_UN_X_TYPE_D (fr rs1, rr rd, .FCLASS_D))
      (fun s => some (s.setX rd (fclassop .d (s.getF rs1)))) := by
  intro s σ h hf he
  refine ⟨_, ?_, (FInv.start h hf he).xwrite rd _⟩
  delta execute; dsimp only
  simp only [execute_F_UN_X_TYPE_D, bind, EStateM.bind, rF_or_X_D_of (hf.f rs1),
    FPBits.float_classify_f64, pure, EStateM.pure, wX_bits_eq, FPBits.fclassop_d]

theorem fclassS_step (rd rs1 : Reg) :
    FPStep (.F_UN_TYPE_X_S (fr rs1, rr rd, .FCLASS_S))
      (fun s => some (s.setX rd (fclassop .s (s.getF rs1)))) := by
  intro s σ h hf he
  refine ⟨_, ?_, (FInv.start h hf he).xwrite rd _⟩
  delta execute; dsimp only
  simp only [execute_F_UN_TYPE_X_S, bind, EStateM.bind, rF_or_X_S_of (hf.f rs1),
    FPBits.float_classify_f32, pure, EStateM.pure, wX_bits_eq, FPBits.fclassop_s]

theorem fmvToIntD_step (rd rs1 : Reg) :
    FPStep (.F_UN_X_TYPE_D (fr rs1, rr rd, .FMV_X_D))
      (fun s => some (s.setX rd (s.getF rs1))) := by
  intro s σ h hf he
  refine ⟨_, ?_, (FInv.start h hf he).xwrite rd _⟩
  delta execute; dsimp only
  simp only [execute_F_UN_X_TYPE_D, bind, EStateM.bind, rF_bits_of_fread (hf.f rs1),
    pure, EStateM.pure, wX_bits_eq, xlen_ge64, flen_ge64, Bool.and_self, assert_true,
    extractLsb_63, sign_extend_64]
  exact congrArg (fun v => EStateM.Result.ok RETIRE_SUCCESS (xwrite rd v σ)) (extractLsb_63 _)

theorem fmvToIntS_step (rd rs1 : Reg) :
    FPStep (.F_UN_TYPE_X_S (fr rs1, rr rd, .FMV_X_W))
      (fun s => some (s.setX rd ((s.getF rs1).extractLsb' 0 32 |>.signExtend 64))) := by
  intro s σ h hf he
  refine ⟨_, ?_, (FInv.start h hf he).xwrite rd _⟩
  delta execute; dsimp only
  simp only [execute_F_UN_TYPE_X_S, bind, EStateM.bind, rF_bits_of_fread (hf.f rs1),
    pure, EStateM.pure, wX_bits_eq, extractLsb_31, sign_extend_32]
  rfl

theorem nan_box_64 (v : BitVec 64) : (nan_box (n := (8 *i 8)) v : BitVec 64) = v := by
  simp only [nan_box, Sail.BitVec.length, ones]
  simp [sail_ones]
  first | rfl | (apply BitVec.eq_of_toNat_eq; simp) | bv_decide

theorem nan_box_32 (v : BitVec 32) : (nan_box (n := (8 *i 8)) v : BitVec 64) = boxS v :=
  FPBits.nan_box_eq v

theorem fmvOfIntD_step (rd rs1 : Reg) :
    FPStep (.F_UN_F_TYPE_D (rr rs1, fr rd, .FMV_D_X))
      (fun s => some (s.setF rd (s.getX rs1))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  refine ⟨_, ?_, (FInv.start h hf he).fwriteD rd _ hm⟩
  delta execute; dsimp only
  simp only [execute_F_UN_F_TYPE_D, bind, EStateM.bind, h.rX rs1, pure, EStateM.pure,
    xlen_ge64, flen_ge64, Bool.and_self, assert_true, extractLsb_63, nan_box_64, wF_bits_eq hm]

theorem fmvOfIntS_step (rd rs1 : Reg) :
    FPStep (.F_UN_TYPE_F_S (rr rs1, fr rd, .FMV_W_X))
      (fun s => some (s.setF rd (boxS ((s.getX rs1).extractLsb' 0 32)))) := by
  intro s σ h hf he
  obtain ⟨m, hm, _⟩ := he.mstatus
  refine ⟨_, ?_, (FInv.start h hf he).fwriteD rd _ hm⟩
  delta execute; dsimp only
  simp only [execute_F_UN_TYPE_F_S, bind, EStateM.bind, h.rX rs1, pure, EStateM.pure,
    extractLsb_31, nan_box_32, wF_bits_eq hm]

/-! ## Sail's execute phase for FP instructions -/

theorem RF.next {s : State} {σ : SState} (h : RF s σ) (l : BitVec 64) : RF (s.next l) σ :=
  ⟨h.f, h.fcsr⟩

theorem FSOn.insert {σ : SState} {reg : Register} (h : FSOn σ) (hr : reg ≠ Register.mstatus)
    (v : RegisterType reg) : FSOn { σ with regs := σ.regs.insert reg v } := by
  obtain ⟨m, hm, hfs⟩ := h.mstatus
  exact ⟨m, by rw [get_insert_ne (Ne.symm hr)]; exact hm, hfs⟩

theorem FPEnv.insert {σ : SState} {reg : Register} (h : FPEnv σ) (hr : reg ≠ Register.mstatus)
    (hr' : reg ≠ Register.misa) (v : RegisterType reg) :
    FPEnv { σ with regs := σ.regs.insert reg v } := by
  obtain ⟨m, hm, hfs⟩ := h.mstatus
  obtain ⟨mi, hmi, hF⟩ := h.misa
  exact ⟨⟨m, by rw [get_insert_ne (Ne.symm hr)]; exact hm, hfs⟩,
    ⟨mi, by rw [get_insert_ne (Ne.symm hr')]; exact hmi, hF⟩⟩

theorem FPEnv.frame {σ σ' : SState} (h : FPEnv σ) (hs : FSOn σ') (hf : SameCfgFP σ σ') :
    FPEnv σ' := by
  obtain ⟨mi, hmi, hF⟩ := h.misa
  exact ⟨hs.mstatus, ⟨mi, by
    rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact hmi, hF⟩⟩

theorem RF.insert {s : State} {σ : SState} (h : RF s σ) {reg : Register} (hr : fnum reg = 0)
    (hc : reg ≠ Register.fcsr) (v : RegisterType reg) : RF s { σ with regs := σ.regs.insert reg v } :=
  ⟨fun r => by rw [fread_insert_other hr]; exact h.f r,
   by rw [get_insert_ne (Ne.symm hc)]; exact h.fcsr⟩

/-- An `FPStep` that succeeds lifts to Sail's execute-and-commit core. -/
theorem sailExecute_fp {ins : instruction} {g : State → Option State} (hst : FPStepE ins g)
    {s s' : State} (hg : g s = some s') (hpc : s'.pc = s.pc) (len : Int) {σ : SState}
    (h : R s σ) (hf : RF s σ) (he : Env σ) (hfe : FPEnv σ) :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧
      R (s'.next (BitVec.ofInt 64 len)) σ' ∧ RF (s'.next (BitVec.ofInt 64 len)) σ' ∧ Env σ' ∧
      FPEnv σ' ∧ σ'.mem = σ.mem := by
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) }
  have h1 : R s σ1 := h.insert_other rfl (by decide) _
  have hf1 : RF s σ1 := hf.insert rfl (by decide) _
  have hfe1 : FPEnv σ1 := hfe.insert (by decide) (by decide) _
  have hst1 := hst s σ1 h1 hf1 (he.frame (SameCfg.insert_nextPC σ _)) hfe1
  rw [hg] at hst1
  obtain ⟨σ2, hx, I⟩ := hst1
  have hn : σ2.regs.get? nextPC = some (Sail.BitVec.addInt s.pc len) := by
    rw [I.npc]; simp [σ1]
  have hpc2 : σ2.regs.get? PC = some s.pc := by rw [I.x.pc, hpc]
  refine ⟨{ σ2 with regs := σ2.regs.insert PC (Sail.BitVec.addInt s.pc len) }, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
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
      exact I.x.x r
    · simp [Sail.BitVec.addInt, State.next, hpc]
  · exact (I.f.insert rfl (by decide) _).next _
  · exact (he.frameFP ((SameCfg.insert_nextPC σ _).toFP.trans I.cfg)).frameFP
      (SameCfg.insert_PC σ2 _).toFP
  · exact hfe.frame (I.env.insert (by decide) _)
      (((SameCfg.insert_nextPC σ _).toFP.trans I.cfg).trans (SameCfg.insert_PC σ2 _).toFP)
  · simp [I.mem, σ1]

/-- An `FPStep` that fails (illegal rounding mode) makes Sail's `execute` report an illegal
instruction, with the state unchanged. -/
theorem execute_fp_illegal {ins : instruction} {g : State → Option State} (hst : FPStepE ins g)
    {s : State} (hg : g s = none) {σ : SState} (h : R s σ) (hf : RF s σ) (he : Env σ)
    (hfe : FPEnv σ) : execute ins σ = .ok (.Illegal_Instruction ()) σ := by
  have := hst s σ h hf he hfe
  rw [hg] at this
  exact this


/-! ## `Zicsr` on `fflags` / `frm` / `fcsr` -/



theorem is_acc_1 (p : Privilege) (at_ : CSRAccessType) : is_CSR_accessible 0x001#12 p at_ =
    (do let a ← currentlyEnabled .Ext_F; let b ← currentlyEnabled .Ext_Zfinx; pure (a || b)) := by
  rfl
theorem is_acc_2 (p : Privilege) (at_ : CSRAccessType) : is_CSR_accessible 0x002#12 p at_ =
    (do let a ← currentlyEnabled .Ext_F; let b ← currentlyEnabled .Ext_Zfinx; pure (a || b)) := by
  rfl
theorem is_acc_3 (p : Privilege) (at_ : CSRAccessType) : is_CSR_accessible 0x003#12 p at_ =
    (do let a ← currentlyEnabled .Ext_F; let b ← currentlyEnabled .Ext_Zfinx; pure (a || b)) := by
  rfl

theorem stateen_1 (at_ : CSRAccessType) :
    stateen_allows_CSR_access 0x001#12 .Machine at_ = pure true := by
  show (if (hartSupports .Ext_Zfinx : Bool) then check_stateen_bit .Machine .STATEEN_FCSR 0
    else pure true) = _
  simp only [hart_Zfinx]; rfl
theorem stateen_2 (at_ : CSRAccessType) :
    stateen_allows_CSR_access 0x002#12 .Machine at_ = pure true := by
  show (if (hartSupports .Ext_Zfinx : Bool) then check_stateen_bit .Machine .STATEEN_FCSR 0
    else pure true) = _
  simp only [hart_Zfinx]; rfl
theorem stateen_3 (at_ : CSRAccessType) :
    stateen_allows_CSR_access 0x003#12 .Machine at_ = pure true := by
  show (if (hartSupports .Ext_Zfinx : Bool) then check_stateen_bit .Machine .STATEEN_FCSR 0
    else pure true) = _
  simp only [hart_Zfinx]; rfl

theorem read_CSR_1 : read_CSR 0x001#12 =
    (do let c ← LeanRV64D.readReg fcsr; pure (zero_extend (m := 64) (_get_Fcsr_FFLAGS c))) := by rfl
theorem read_CSR_2 : read_CSR 0x002#12 =
    (do let c ← LeanRV64D.readReg fcsr; pure (zero_extend (m := 64) (_get_Fcsr_FRM c))) := by rfl
theorem read_CSR_3 : read_CSR 0x003#12 =
    (do let c ← LeanRV64D.readReg fcsr; pure (zero_extend (m := 64) c)) := by rfl

theorem zicsr_en (σ : SState) : currentlyEnabled .Ext_Zicsr σ = .ok true σ := by
  simp [currentlyEnabled, hartSupports, pure, EStateM.pure]

theorem zfinx_en {σ : SState} (he : Env σ) : currentlyEnabled .Ext_Zfinx σ = .ok false σ := by
  simp only [currentlyEnabled, bind, EStateM.bind, zicsr_en, is_zfinx_enabled_by_stateen,
    readReg_of_get he.priv, check_stateen_bit, hart_Zfinx, pure, EStateM.pure, Bool.false_and]

theorem f_en {σ : SState} (hfe : FPEnv σ) : currentlyEnabled .Ext_F σ = .ok true σ := by
  obtain ⟨mi, hmi, hF, _⟩ := hfe.misa
  obtain ⟨m, hm, hfs⟩ := hfe.mstatus
  simp only [currentlyEnabled, bind, EStateM.bind, zicsr_en, readReg_of_get hmi,
    readReg_of_get hm, hart_F, hF, pure, EStateM.pure]
  have h1 : (_get_Mstatus_FS m != 0#2) = true := by
    simp only [bne, BEq.beq, Bool.not_eq_true', decide_eq_false_iff_not]; exact hfs
  simp only [h1]; rfl

abbrev IsFCsr (c : BitVec 12) : Prop := c = 0x001#12 ∨ c = 0x002#12 ∨ c = 0x003#12

theorem check_ok {σ : SState} (he : Env σ) (hfe : FPEnv σ) {c : BitVec 12} (hc : IsFCsr c)
    (at_ : CSRAccessType) : check_CSR_result c .Machine at_ σ = .ok (.CSR_Check_OK ()) σ := by
  rcases hc with rfl | rfl | rfl <;>
  · simp only [check_CSR_result, check_CSR, check_CSR_priv, privLevel_to_CSR_privbits, bind,
      EStateM.bind, pure, EStateM.pure, is_acc_1, is_acc_2, is_acc_3, stateen_1, stateen_2,
      stateen_3, f_en hfe, zfinx_en he]
    cases at_ <;> rfl

theorem write_CSR_1 (w : BitVec 64) : write_CSR 0x001#12 w =
    (do let c ← LeanRV64D.readReg fcsr
        write_fcsr (_get_Fcsr_FRM c) (Sail.BitVec.extractLsb w 4 0)
        let c' ← LeanRV64D.readReg fcsr
        pure (Sail.Result.Ok (zero_extend (m := 64) (_get_Fcsr_FFLAGS c'))) :
      SailM (Sail.Result (BitVec 64) Unit)) := by rfl
theorem write_CSR_2 (w : BitVec 64) : write_CSR 0x002#12 w =
    (do let c ← LeanRV64D.readReg fcsr
        write_fcsr (Sail.BitVec.extractLsb w 2 0) (_get_Fcsr_FFLAGS c)
        let c' ← LeanRV64D.readReg fcsr
        pure (Sail.Result.Ok (zero_extend (m := 64) (_get_Fcsr_FRM c'))) :
      SailM (Sail.Result (BitVec 64) Unit)) := by rfl
theorem write_CSR_3 (w : BitVec 64) : write_CSR 0x003#12 w =
    (do write_fcsr (Sail.BitVec.extractLsb w 7 5) (Sail.BitVec.extractLsb w 4 0)
        let c' ← LeanRV64D.readReg fcsr
        pure (Sail.Result.Ok (zero_extend (m := 64) c')) :
      SailM (Sail.Result (BitVec 64) Unit)) := by rfl

/-- Sail state after `write_fcsr` on a state whose `fcsr` is `fcsrOf s` and `mstatus` is `m`. -/
def fcsrS (t : State) (m : BitVec 64) (σ : SState) : SState :=
  let σ1 : SState := { σ with regs := σ.regs.insert fcsr (fcsrOf t) }
  { σ1 with regs := σ1.regs.insert mstatus (mstDirty m) }

theorem write_fcsr_eq {s : State} {σ : SState} {m : BitVec 64}
    (hc : σ.regs.get? fcsr = some (fcsrOf s)) (hm : σ.regs.get? mstatus = some m)
    (frm : BitVec 3) (fl : BitVec 5) :
    write_fcsr frm fl σ = .ok () (fcsrS { s with frm := frm, fflags := fl } m σ) := by
  have hv : Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange (fcsrOf s) 7 5 frm) 4 0 fl =
      fcsrOf { s with frm := frm, fflags := fl } := by
    simp only [fcsrOf, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']; bv_decide
  have hm1 : ({ σ with regs := σ.regs.insert fcsr (fcsrOf { s with frm := frm, fflags := fl }) } :
      SState).regs.get? mstatus = some m := by
    rw [get_insert_ne (by decide)]; exact hm
  simp only [write_fcsr, bind, EStateM.bind, readReg_of_get hc, writeReg_eq, readReg_insert_self,
    regs_insert_insert, hv, dirty_fd_context_if_present]
  sail_asserts
  rw [dirty_fd_context_eq hm1]; rfl

theorem csrWrite_x (s : State) (c : BitVec 12) (w : BitVec 64) :
    (csrWrite s c w).x = s.x ∧ (csrWrite s c w).f = s.f ∧ (csrWrite s c w).pc = s.pc ∧
      (csrWrite s c w).mem = s.mem := by
  unfold csrWrite; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem FInv.fcsrW {s : State} {σ0 σ : SState} (h : FInv s σ0 σ) (t : State) (hx : t.x = s.x)
    (hf : t.f = s.f) (hpc : t.pc = s.pc) {m : BitVec 64} (hm : σ.regs.get? mstatus = some m) :
    FInv t σ0 (fcsrS t m σ) := by
  have h1 : FInv t σ0 { σ with regs := σ.regs.insert fcsr (fcsrOf t) } := {
    x := ⟨fun r => by
        rw [xread_insert_other r rfl, show t.getX r = s.getX r by simp [State.getX, hx]]
        exact h.x.x r,
      by rw [get_insert_ne (by decide), hpc]; exact h.x.pc⟩
    f := ⟨fun r => by
        rw [fread_insert_other rfl, show t.getF r = s.getF r by simp [State.getF, hf]]
        exact h.f.f r, get_insert_self' _⟩
    env := by
      obtain ⟨m, hm, hfs⟩ := h.env.mstatus
      exact ⟨m, by rw [get_insert_ne (by decide)]; exact hm, hfs⟩
    cfg := h.cfg.trans fun reg _ _ _ _ hc _ => get_insert_ne hc _
    mem := h.mem
    npc := by rw [get_insert_ne (by decide)]; exact h.npc
    mst := h.mst.of_eq (get_insert_ne (by decide) _) }
  exact h1.dirty (by rw [get_insert_ne (by decide)]; exact hm)

theorem zero_extend_eq {n : Nat} (v : BitVec n) :
    (zero_extend (m := 64) v : BitVec 64) = v.setWidth 64 := rfl

theorem read_CSR_ok {s : State} {σ : SState} (hfc : σ.regs.get? fcsr = some (fcsrOf s))
    {c : BitVec 12} (hc : IsFCsr c) :
    ∃ old, csrRead s c = some old ∧ read_CSR c σ = .ok old σ := by
  rcases hc with rfl | rfl | rfl
  · refine ⟨_, rfl, ?_⟩
    simp only [read_CSR_1, bind, EStateM.bind, readReg_of_get hfc, pure, EStateM.pure,
      fflags_fcsrOf]
    rw [zero_extend_eq]
  · refine ⟨_, rfl, ?_⟩
    simp only [read_CSR_2, bind, EStateM.bind, readReg_of_get hfc, pure, EStateM.pure,
      frm_fcsrOf]
    rw [zero_extend_eq]
  · refine ⟨_, rfl, ?_⟩
    simp only [read_CSR_3, bind, EStateM.bind, readReg_of_get hfc, pure, EStateM.pure]
    congr 1; simp only [zero_extend, Sail.BitVec.zeroExtend, fcsrOf]; bv_decide

theorem write_CSR_ok {s : State} {σ : SState} {m : BitVec 64}
    (hfc : σ.regs.get? fcsr = some (fcsrOf s)) (hm : σ.regs.get? mstatus = some m)
    {c : BitVec 12} (hc : IsFCsr c) (w : BitVec 64) :
    ∃ fin, write_CSR c w σ = .ok (.Ok fin) (fcsrS (csrWrite s c w) m σ) := by
  have hr : ∀ t : State, LeanRV64D.readReg fcsr (fcsrS t m σ) =
      .ok (fcsrOf t) (fcsrS t m σ) := fun t =>
    readReg_of_get (by simp [fcsrS, Std.ExtDHashMap.get?_insert])
  rcases hc with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩; rotate_left
    simp only [write_CSR_1, bind, EStateM.bind, readReg_of_get hfc, frm_fcsrOf,
      write_fcsr_eq hfc hm, hr, pure, EStateM.pure]
    rfl
  · refine ⟨?_, ?_⟩; rotate_left
    simp only [write_CSR_2, bind, EStateM.bind, readReg_of_get hfc, fflags_fcsrOf,
      write_fcsr_eq hfc hm, hr, pure, EStateM.pure]
    rfl
  · refine ⟨?_, ?_⟩; rotate_left
    simp only [write_CSR_3, bind, EStateM.bind, write_fcsr_eq hfc hm, hr, pure, EStateM.pure]
    rfl

theorem csr_cbs {c : BitVec 12} (hc : IsFCsr c) (v : BitVec 64) (σ : SState) :
    csr_id_read_callback c v σ = .ok () σ ∧ csr_id_write_callback c v σ = .ok () σ := by
  rcases hc with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem doCSR_read {s : State} {σ : SState} (hf : RF s σ) (he : Env σ)
    (hfe : FPEnv σ) {c : BitVec 12} (hc : IsFCsr c) {old : BitVec 64} (hold : csrRead s c = some old)
    (v : BitVec 64) (rd : Reg) (op : csrop) :
    doCSR c v (rr rd) op .CSRRead σ = .ok RETIRE_SUCCESS (xwrite rd old σ) := by
  obtain ⟨old', hold', hread⟩ := read_CSR_ok hf.fcsr hc
  rw [hold] at hold'; cases hold'
  have hcb := (csr_cbs hc old σ).1
  have hck := check_ok he hfe hc .CSRRead
  have e1 : (CSRAccessType.CSRRead != CSRAccessType.CSRWrite) = true := rfl
  have e2 : (CSRAccessType.CSRRead == CSRAccessType.CSRRead) = true := rfl
  rcases hc with rfl | rfl | rfl <;>
  · simp only [doCSR, bind, EStateM.bind, readReg_of_get he.priv, hck, pure,
      EStateM.pure, ext_check_CSR, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, e1, e2, hread, wX_bits_eq]
    rfl

def csrNew (op : csrop) (old v : BitVec 64) : BitVec 64 :=
  match op with
  | .CSRRW => v
  | .CSRRS => old ||| v
  | .CSRRC => old &&& ~~~v

theorem doCSR_W {s : State} {σ : SState} (hf : RF s σ) (he : Env σ)
    (hfe : FPEnv σ) {c : BitVec 12} (hc : IsFCsr c)
    {m : BitVec 64} (hm : σ.regs.get? mstatus = some m) (v : BitVec 64) (rd : Reg) :
    doCSR c v (rr rd) .CSRRW .CSRWrite σ =
      .ok RETIRE_SUCCESS (xwrite rd 0#64 (fcsrS (csrWrite s c v) m σ)) := by
  have hck := check_ok he hfe hc .CSRWrite
  obtain ⟨fin, hw⟩ := write_CSR_ok hf.fcsr hm hc v
  have e1 : (CSRAccessType.CSRWrite != CSRAccessType.CSRWrite) = false := rfl
  have e2 : (CSRAccessType.CSRWrite == CSRAccessType.CSRRead) = false := rfl
  rcases hc with rfl | rfl | rfl <;>
  · simp only [doCSR, bind, EStateM.bind, readReg_of_get he.priv, hck, pure,
      EStateM.pure, ext_check_CSR, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, e1, e2, wX_bits_eq]
    split <;> rename_i heq
    · cases heq; simp only [hw, EStateM.bind, wX_bits_eq]; rfl
    · cases heq

theorem doCSR_RW {s : State} {σ : SState} (hf : RF s σ) (he : Env σ)
    (hfe : FPEnv σ) {c : BitVec 12} (hc : IsFCsr c) {old : BitVec 64} (hold : csrRead s c = some old)
    {m : BitVec 64} (hm : σ.regs.get? mstatus = some m) (v : BitVec 64) (rd : Reg) (op : csrop) :
    doCSR c v (rr rd) op .CSRReadWrite σ =
      .ok RETIRE_SUCCESS (xwrite rd old (fcsrS (csrWrite s c (csrNew op old v)) m σ)) := by
  obtain ⟨old', hold', hread⟩ := read_CSR_ok hf.fcsr hc
  rw [hold] at hold'; cases hold'
  have hck := check_ok he hfe hc .CSRReadWrite
  have e1 : (CSRAccessType.CSRReadWrite != CSRAccessType.CSRWrite) = true := rfl
  have e2 : (CSRAccessType.CSRReadWrite == CSRAccessType.CSRRead) = false := rfl
  obtain ⟨fin, hw⟩ := write_CSR_ok hf.fcsr hm hc (csrNew op old v)
  cases op <;>
  · simp only [csrNew] at hw ⊢
    rcases hc with rfl | rfl | rfl <;>
    · simp only [doCSR, bind, EStateM.bind, readReg_of_get he.priv, hck, pure,
        EStateM.pure, ext_check_CSR, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, e1, e2, hread, wX_bits_eq]
      split <;> rename_i heq
      · cases heq
        split <;> rename_i heq2 <;> rw [hw] at heq2 <;> cases heq2
        simp only [EStateM.bind, wX_bits_eq]; rfl
      · cases heq

theorem rr_eq_zreg (r : Reg) : (rr r == zreg) = decide (r = 0) := by
  show (r == (0#5 : BitVec 5)) = _
  simp only [BEq.beq]
  rfl

def csrOpToSail : CsrOp → csrop
  | .rw => .CSRRW | .rs => .CSRRS | .rc => .CSRRC

/-- The Sail instruction for a user-model `Zicsr` instruction. -/
noncomputable def csrToSail (op : CsrOp) (imm : Bool) (rd : Reg) (src : BitVec 5) (c : BitVec 12) :
    instruction :=
  if imm then .CSRImm (c, src, rr rd, csrOpToSail op) else .CSRReg (c, rr src, rr rd, csrOpToSail op)

/-- The user model's update for a `Zicsr` instruction (as in `exec`, without `next`). -/
def csrG (op : CsrOp) (imm : Bool) (rd : Reg) (src : BitVec 5) (c : BitVec 12) (s : State) :
    Option State :=
  match csrRead s c with
  | none => none
  | some old =>
    let v : BitVec 64 := if imm then src.setWidth 64 else s.getX src
    let writes := op == .rw || src != 0
    let new := match op with
      | .rw => v
      | .rs => old ||| v
      | .rc => old &&& ~~~v
    let s' := if writes then csrWrite s c new else s
    some (s'.setX rd old)

theorem bv0_5 : (0#5 : BitVec 5) = 0 := rfl

theorem csr_step (op : CsrOp) (imm : Bool) (rd : Reg) (src : BitVec 5) {c : BitVec 12}
    (hc : IsFCsr c) : FPStepE (csrToSail op imm rd src c) (csrG op imm rd src c) := by
  intro s σ h hf he hfe
  obtain ⟨old, hold, _⟩ := read_CSR_ok hf.fcsr hc
  obtain ⟨m, hm, _⟩ := hfe.mstatus
  have I0 := FInv.start h hf hfe
  have hw := fun t hx hf' hpc => I0.fcsrW t hx hf' hpc hm
  simp only [csrG, hold]
  by_cases hrd : rd = 0 <;> by_cases hs : src = 0 <;> cases op <;> cases imm <;>
  · simp only [csrToSail, csrOpToSail, Bool.false_eq_true, ↓reduceIte]
    delta execute; dsimp only
    simp only [execute_CSRReg, execute_CSRImm, bind, EStateM.bind, h.rX, rr_eq_zreg, hrd, hs,
      decide_true, decide_false, csr_access_type, zeros, zero_extend_eq, beq_iff_eq, bne_iff_ne,
      ne_eq, reduceCtorEq, Bool.or_false, Bool.false_or, Bool.or_true, decide_eq_true_eq,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, FPBits.zero_eq', beq_self_eq_true]
    try simp only [BEq.beq, bne, decide_true, decide_false, hs, Bool.not_true, Bool.not_false,
      Bool.or_false, Bool.or_true, Bool.false_or, ↓reduceIte, Bool.false_eq_true, reduceCtorEq,
      decide_eq_true_eq, csr_access_type, BitVec.setWidth_zero, bv0_5, hrd]
    first
    | (rw [doCSR_read hf he hfe hc hold]; exact ⟨_, rfl, I0.xwrite _ old⟩)
    | (rw [doCSR_W hf he hfe hc hm]
       exact ⟨_, rfl, (hw _ (csrWrite_x ..).1 (csrWrite_x ..).2.1 (csrWrite_x ..).2.2.1).xwrite _ old⟩)
    | (rw [doCSR_RW hf he hfe hc hold hm]
       exact ⟨_, rfl, (hw _ (csrWrite_x ..).1 (csrWrite_x ..).2.1 (csrWrite_x ..).2.2.1).xwrite _ old⟩)


/-! ## Instruction-level refinement -/

/-- The Sail instruction a user-model F/D register instruction corresponds to (`none` for the other
instructions, for the reserved rounding modes 5 and 6, which Sail's decoder rejects, and for the
non-decodable `fcvt.s.s`/`fcvt.d.d`). -/
noncomputable def toSailFP : Instr → Option instruction
  | .fma op .d rd rs1 rs2 rs3 rm =>
    (rmSail rm).map fun r => .F_MADD_TYPE_D (fr rs3, fr rs2, fr rs1, r, fr rd, fmaDToSail op)
  | .fma op .s rd rs1 rs2 rs3 rm =>
    (rmSail rm).map fun r => .F_MADD_TYPE_S (fr rs3, fr rs2, fr rs1, r, fr rd, fmaSToSail op)
  | .fbin op .d rd rs1 rs2 rm =>
    (rmSail rm).map fun r => .F_BIN_RM_TYPE_D (fr rs2, fr rs1, r, fr rd, fbinDToSail op)
  | .fbin op .s rd rs1 rs2 rm =>
    (rmSail rm).map fun r => .F_BIN_RM_TYPE_S (fr rs2, fr rs1, r, fr rd, fbinSToSail op)
  | .fsqrt .d rd rs1 rm => (rmSail rm).map fun r => .F_UN_RM_FF_TYPE_D (fr rs1, r, fr rd, .FSQRT_D)
  | .fsqrt .s rd rs1 rm => (rmSail rm).map fun r => .F_UN_RM_FF_TYPE_S (fr rs1, r, fr rd, .FSQRT_S)
  | .fsgnj op .d rd rs1 rs2 => some (.F_BIN_F_TYPE_D (fr rs2, fr rs1, fr rd, sgnjDToSail op))
  | .fsgnj op .s rd rs1 rs2 => some (.F_BIN_TYPE_F_S (fr rs2, fr rs1, fr rd, sgnjSToSail op))
  | .fminmax isMax .d rd rs1 rs2 =>
    some (.F_BIN_F_TYPE_D (fr rs2, fr rs1, fr rd, minmaxDToSail isMax))
  | .fminmax isMax .s rd rs1 rs2 =>
    some (.F_BIN_TYPE_F_S (fr rs2, fr rs1, fr rd, minmaxSToSail isMax))
  | .fcmp op .d rd rs1 rs2 => some (.F_BIN_X_TYPE_D (fr rs2, fr rs1, rr rd, cmpDToSail op))
  | .fcmp op .s rd rs1 rs2 => some (.F_BIN_TYPE_X_S (fr rs2, fr rs1, rr rd, cmpSToSail op))
  | .fclass .d rd rs1 => some (.F_UN_X_TYPE_D (fr rs1, rr rd, .FCLASS_D))
  | .fclass .s rd rs1 => some (.F_UN_TYPE_X_S (fr rs1, rr rd, .FCLASS_S))
  | .fcvtFF .s .d rd rs1 rm =>
    (rmSail rm).map fun r => .F_UN_RM_FF_TYPE_D (fr rs1, r, fr rd, .FCVT_S_D)
  | .fcvtFF .d .s rd rs1 rm =>
    (rmSail rm).map fun r => .F_UN_RM_FF_TYPE_D (fr rs1, r, fr rd, .FCVT_D_S)
  | .fcvtToInt .d signed long rd rs1 rm =>
    (rmSail rm).map fun r => .F_UN_RM_FX_TYPE_D (fr rs1, r, rr rd, fxDToSail signed long)
  | .fcvtToInt .s signed long rd rs1 rm =>
    (rmSail rm).map fun r => .F_UN_RM_FX_TYPE_S (fr rs1, r, rr rd, fxSToSail signed long)
  | .fcvtOfInt .d signed long rd rs1 rm =>
    (rmSail rm).map fun r => .F_UN_RM_XF_TYPE_D (rr rs1, r, fr rd, xfDToSail signed long)
  | .fcvtOfInt .s signed long rd rs1 rm =>
    (rmSail rm).map fun r => .F_UN_RM_XF_TYPE_S (rr rs1, r, fr rd, xfSToSail signed long)
  | .fmvToInt .d rd rs1 => some (.F_UN_X_TYPE_D (fr rs1, rr rd, .FMV_X_D))
  | .fmvToInt .s rd rs1 => some (.F_UN_TYPE_X_S (fr rs1, rr rd, .FMV_X_W))
  | .fmvOfInt .d rd rs1 => some (.F_UN_F_TYPE_D (rr rs1, fr rd, .FMV_D_X))
  | .fmvOfInt .s rd rs1 => some (.F_UN_TYPE_F_S (rr rs1, fr rd, .FMV_W_X))
  | .csr op imm rd src c => if IsFCsr c then some (csrToSail op imm rd src c) else none
  | _ => none

/-- Every translated instruction is an `FPStep` for the user model's update: `exec i len s` is
`throw .illegal` if `g s = none` and `pure ((g s).next len)` otherwise, and `g` keeps `pc`. -/
theorem toSailFP_step {i : Instr} {ins : instruction} (hi : toSailFP i = some ins) :
    ∃ g : State → Option State, FPStepE ins g ∧
      (∀ s len, exec i len s = match g s with
        | none => throw .illegal
        | some s' => pure (s'.next len)) ∧
      (∀ s s', g s = some s' → s'.pc = s.pc ∧ s'.mem = s.mem) := by
  have keep : ∀ (s : State) r v, (s.setF r v).pc = s.pc ∧ (s.setF r v).mem = s.mem :=
    fun _ _ _ => ⟨rfl, rfl⟩
  have keepR : ∀ (s : State) r (p : BitVec 5 × BitVec 64),
      (s.fpResult r p).pc = s.pc ∧ (s.fpResult r p).mem = s.mem := fun _ _ _ => ⟨rfl, rfl⟩
  have keepX : ∀ (s : State) r v, (s.setX r v).pc = s.pc ∧ (s.setX r v).mem = s.mem :=
    fun s r v => ⟨State.pc_setX s r v, State.mem_setX s r v⟩
  cases i <;> try (simp only [toSailFP, reduceCtorEq] at hi; done)
  case fma op fmt rd rs1 rs2 rs3 rm =>
    cases fmt <;> simp only [toSailFP] at hi
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fmaS_step op rd rs1 rs2 rs3 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fmaD_step op rd rs1 rs2 rs3 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
  case fbin op fmt rd rs1 rs2 rm =>
    cases fmt <;> simp only [toSailFP] at hi
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fbinS_step op rd rs1 rs2 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fbinD_step op rd rs1 rs2 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
  case fsqrt fmt rd rs1 rm =>
    cases fmt <;> simp only [toSailFP] at hi
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fsqrtS_step rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fsqrtD_step rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
  case fsgnj op fmt rd rs1 rs2 =>
    cases fmt <;> simp only [toSailFP, Option.some.injEq] at hi <;> subst hi
    · exact ⟨_, (fsgnjS_step op rd rs1 rs2).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keep ..⟩
    · exact ⟨_, (fsgnjD_step op rd rs1 rs2).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keep ..⟩
  case fminmax isMax fmt rd rs1 rs2 =>
    cases fmt <;> simp only [toSailFP, Option.some.injEq] at hi <;> subst hi
    · exact ⟨_, (fminmaxS_step isMax rd rs1 rs2).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepR ..⟩
    · exact ⟨_, (fminmaxD_step isMax rd rs1 rs2).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepR ..⟩
  case fcmp op fmt rd rs1 rs2 =>
    cases fmt <;> simp only [toSailFP, Option.some.injEq] at hi <;> subst hi
    · exact ⟨_, (fcmpS_step op rd rs1 rs2).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepX ..⟩
    · exact ⟨_, (fcmpD_step op rd rs1 rs2).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepX ..⟩
  case fclass fmt rd rs1 =>
    cases fmt <;> simp only [toSailFP, Option.some.injEq] at hi <;> subst hi
    · exact ⟨_, (fclassS_step rd rs1).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepX ..⟩
    · exact ⟨_, (fclassD_step rd rs1).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepX ..⟩
  case fmvToInt fmt rd rs1 =>
    cases fmt <;> simp only [toSailFP, Option.some.injEq] at hi <;> subst hi
    · exact ⟨_, (fmvToIntS_step rd rs1).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepX ..⟩
    · exact ⟨_, (fmvToIntD_step rd rs1).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keepX ..⟩
  case fmvOfInt fmt rd rs1 =>
    cases fmt <;> simp only [toSailFP, Option.some.injEq] at hi <;> subst hi
    · exact ⟨_, (fmvOfIntS_step rd rs1).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keep ..⟩
    · exact ⟨_, (fmvOfIntD_step rd rs1).toE, fun s len => rfl, fun s s' hg => by obtain rfl := Option.some.inj hg; exact keep ..⟩
  case fcvtFF dst src rd rs1 rm =>
    cases dst <;> cases src <;> simp only [toSailFP] at hi
    · simp only [toSailFP, reduceCtorEq] at hi
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fcvtSD_step rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fcvtDS_step rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
    · simp only [toSailFP, reduceCtorEq] at hi
  case fcvtToInt fmt signed long rd rs1 rm =>
    cases fmt <;> simp only [toSailFP] at hi
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fcvtToIntS_step signed long rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepX ..⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fcvtToIntD_step signed long rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepX ..⟩
  case csr op imm rd src c =>
    by_cases hc : IsFCsr c
    · simp only [toSailFP, hc, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      refine ⟨_, csr_step op imm rd src hc, fun s len => ?_, fun s s' hg => ?_⟩
      · simp only [exec, csrG]; cases csrRead s c <;> rfl
      · simp only [csrG] at hg
        split at hg
        · cases hg
        · obtain rfl := Option.some.inj hg
          refine ⟨(keepX _ _ _).1.trans ?_, (keepX _ _ _).2.trans ?_⟩ <;> split
          all_goals first | rfl | exact (csrWrite_x ..).2.2.1 | exact (csrWrite_x ..).2.2.2
    · simp only [toSailFP, hc, ↓reduceIte, reduceCtorEq] at hi
  case fcvtOfInt fmt signed long rd rs1 rm =>
    cases fmt <;> simp only [toSailFP] at hi
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fcvtOfIntS_step signed long rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨_, (fcvtOfIntD_step signed long rd rs1 hr).toE, fun s len => by simp only [exec]; cases s.resolveRm rm <;> rfl,
        fun s s' hg => by obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hg; exact keepR ..⟩

/-- **Step refinement for F/D register instructions.** If the user model executes a translated
instruction `i` from `s` to `s'`, then Sail's execute phase for the corresponding instruction,
started in any Sail state `σ` related to `s` (integer and FP registers, `fcsr`) that satisfies `Env`
and `FPEnv`, retires successfully in a state related to `s'` that still satisfies `Env` and `FPEnv`.
Memory is untouched on both sides. -/
theorem exec_refines_fp {i : Instr} {ins : instruction} (hi : toSailFP i = some ins) (len : Int)
    {s s' : State} {σ : SState} (h : R s σ) (hf : RF s σ) (he : Env σ) (hfe : FPEnv σ)
    (hs : exec i (BitVec.ofInt 64 len) s = .ok s') :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ RF s' σ' ∧ Env σ' ∧
      FPEnv σ' ∧ σ'.mem = σ.mem ∧ s'.mem = s.mem := by
  obtain ⟨g, hst, hex, hkeep⟩ := toSailFP_step hi
  rw [hex] at hs
  cases hg : g s with
  | none => rw [hg] at hs; cases hs
  | some t =>
    rw [hg] at hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    obtain ⟨hpc, hmem⟩ := hkeep s t hg
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := sailExecute_fp hst hg hpc len h hf he hfe
    exact ⟨σ', h1, h2, h3, h4, h5, h6, hmem⟩

/-- **Illegal instructions.** If the user model stops on a translated instruction (an invalid
dynamic rounding mode), then it stops with `illegal`, and Sail's `execute` reports an illegal
instruction without changing its state. -/
theorem exec_illegal_fp {i : Instr} {ins : instruction} (hi : toSailFP i = some ins) (len : BitVec 64)
    {s : State} {e : Exit} {σ : SState} (h : R s σ) (hf : RF s σ) (he : Env σ) (hfe : FPEnv σ)
    (hs : exec i len s = .error e) :
    e = .illegal ∧ execute ins σ = .ok (.Illegal_Instruction ()) σ := by
  obtain ⟨g, hst, hex, _⟩ := toSailFP_step hi
  rw [hex] at hs
  cases hg : g s with
  | none =>
    rw [hg] at hs
    simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at hs
    exact ⟨hs.symm, execute_fp_illegal hst hg h hf he hfe⟩
  | some t => rw [hg] at hs; cases hs


end RV64.User.SailRefine
