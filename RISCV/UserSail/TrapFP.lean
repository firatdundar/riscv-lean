import RISCV.UserSail.Trap
import RISCV.UserSail.FPStep

/-!
# The trap after `ecall` / `ebreak`, with floating point

`Trap` gives the Sail state after `try_step` traps at an `ecall`/`ebreak`. Here the same under the FP
invariant `InvFP`: the trap leaves `f0..f31` and `fcsr` alone, and keeps `mstatus.FS` (it changes only
`MIE`/`MPIE`/`MPP`/`MPELP`), so the FP relation `RF` and `FPEnv` survive the trap.

Like `FP`, this file needs Sail patched with `deaxiomatize_sail.py --shared --fix-flen`.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

/-- `RF` depends only on `f0..f31` and `fcsr`. -/
theorem RF.regs_frame {s : State} {σ σ' : SState} (h : RF s σ)
    (hf : ∀ reg, fnum reg ≠ 0 ∨ reg = Register.fcsr → σ'.regs.get? reg = σ.regs.get? reg) : RF s σ' where
  f r := by
    rw [← h.f r]
    apply fread_congr
    rintro _ rfl
    exact hf (fidx r) (Or.inl (by rw [fnum_fidx]; omega))
  fcsr := by rw [hf _ (Or.inr rfl)]; exact h.fcsr

/-- The trap keeps `mstatus.FS`. -/
theorem trapMstatus_FS (m : BitVec 64) : _get_Mstatus_FS (trapMstatus m) = _get_Mstatus_FS m := by
  simp only [_get_Mstatus_FS, trapMstatus, Sail.BitVec.extractLsb]
  bv_decide

theorem fnum_ne_zero_ne {reg r : Register} (h : fnum reg ≠ 0 ∨ reg = Register.fcsr) (hr : fnum r = 0)
    (hr' : r ≠ Register.fcsr) : reg ≠ r := by
  rintro rfl; rcases h with h | h
  · exact h hr
  · exact hr' h

theorem TrapPost.rf {σ σ' : SState} {pc tval : BitVec 64} {cause : BitVec 6}
    (h : TrapPost σ σ' pc cause tval) {s : State} (hf : RF s σ) : RF s σ' :=
  hf.regs_frame fun reg hr => h.frame reg (fnum_ne_zero_ne hr rfl (by decide))
    (fnum_ne_zero_ne hr rfl (by decide)) (fnum_ne_zero_ne hr rfl (by decide))
    (fnum_ne_zero_ne hr rfl (by decide)) (fnum_ne_zero_ne hr rfl (by decide))
    (fnum_ne_zero_ne hr rfl (by decide)) (fnum_ne_zero_ne hr rfl (by decide))

theorem TrapPost.fpEnv {σ σ' : SState} {pc tval : BitVec 64} {cause : BitVec 6}
    (h : TrapPost σ σ' pc cause tval) (hf : FPEnv σ) : FPEnv σ' where
  mstatus := by
    obtain ⟨m, hm, hfs⟩ := hf.mstatus
    obtain ⟨m', hm', hm''⟩ := h.mstatus
    rw [hm] at hm'; cases hm'
    exact ⟨_, hm'', by rw [trapMstatus_FS]; exact hfs⟩
  misa := by
    rw [h.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hf.misa

/-- **`ecall` trap with FP.** As `trap_ecall`, from the FP invariant; additionally the FP registers,
`fcsr` (`RF`) and the FP environment (`FPEnv`) are kept. -/
theorem trap_ecall_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : InvFP E dom s σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false)
    {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ecall, len)) {D : instruction}
    (hdec : SailDecodes E s D) (hruns : Runs D (.ECALL ())) :
    RV64.User.step s = .error .ecall ∧ ∃ σ', try_step k false σ = .ok false σ' ∧
      TrapPost σ σ' s.pc 11#6 0#64 ∧ (∀ r, xread r σ' = some (s.getX r)) ∧ RF s σ' ∧
      FPEnv σ' ∧ RMem dom s σ' := by
  obtain ⟨h1, σ', h2, h3, h4, h5⟩ :=
    trap_ecall (fun σ σ' h hf => hE σ σ' h hf.toFP) k hinv.toInv ht hf hpc0 hfu hdec hruns
  exact ⟨h1, σ', h2, h3, h4, h3.rf hinv.rf, h3.fpEnv hinv.fenv, h5⟩

/-- **`ebreak` trap with FP.** As `trap_ebreak`, keeping `RF` and `FPEnv`. -/
theorem trap_ebreak_fp {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfgFP σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : InvFP E dom s σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false)
    {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ebreak, len)) {D : instruction}
    (hdec : SailDecodes E s D) (hruns : Runs D (.EBREAK ())) :
    RV64.User.step s = .error .ebreak ∧ ∃ σ', try_step k false σ = .ok false σ' ∧
      TrapPost σ σ' s.pc 3#6 s.pc ∧ (∀ r, xread r σ' = some (s.getX r)) ∧ RF s σ' ∧
      FPEnv σ' ∧ RMem dom s σ' := by
  obtain ⟨h1, σ', h2, h3, h4, h5⟩ :=
    trap_ebreak (fun σ σ' h hf => hE σ σ' h hf.toFP) k hinv.toInv ht hf hpc0 hfu hdec hruns
  exact ⟨h1, σ', h2, h3, h4, h3.rf hinv.rf, h3.fpEnv hinv.fenv, h5⟩

end RV64.User.SailRefine
