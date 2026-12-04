import RISCV.UserSail.FP
import RISCV.UserSail.Mem

/-!
# Refinement against Sail: floating-point loads and stores

Extends `RISCV.UserSail.Mem` (integer loads/stores) and `RISCV.UserSail.FP` (F/D register
instructions) to `flw`/`fld`/`fsw`/`fsd`, aligned and misaligned.

* `flw` reads 4 bytes and NaN-boxes them (`boxS` = Sail's `nan_box`); `fld` reads 8 bytes. Sail's
  `wF_bits` also marks the FP state dirty (`mstatus.FS := Dirty`, `SD := 1`).
* `fsw` stores the low 32 bits of `f rs2` (not unboxed: Sail stores the raw low half, as does the
  user model); `fsd` all 64.
* Address computation, PMA/PMP checks and misaligned splitting are exactly those of the integer
  accesses, so the preconditions are those of `exec_refines_mem` (`MemEnv`, `Access`, `RMem dom`).
  `execute_LOAD_FP`/`execute_STORE_FP` themselves do not test `mstatus.FS`/`misa` (the decoder
  does), so `FPEnv` is only needed to keep the FP relation.

Like `FP`, this file needs Sail patched with `deaxiomatize_sail.py --shared --fix-flen` (without
`--fix-flen` Sail's F registers are 8 bits wide).
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

/-- Width in bytes of an FP load/store. -/
def fWidth : Width → Nat
  | .w => 4 | .d => 8

/-- The value an FP load writes to `f rd`. -/
def floadValue (s : State) (wd : Width) (a : BitVec 64) : BitVec 64 :=
  match wd with
  | .w => boxS (s.read32 a)
  | .d => s.read64 a

/-- The state after an FP store (before the `pc` update). -/
def fstoreValue (s : State) (wd : Width) (a v : BitVec 64) : State :=
  match wd with
  | .w => s.write32 a (v.extractLsb' 0 32)
  | .d => s.write64 a v

theorem exec_fload (wd : Width) (rd rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (s : State) :
    exec (.fload wd rd rs1 imm) len s =
      .ok ((s.setF rd (floadValue s wd (s.getX rs1 + imm.signExtend 64))).next len) := by
  cases wd <;> rfl

theorem exec_fstore (wd : Width) (rs1 rs2 : Reg) (imm : BitVec 12) (len : BitVec 64) (s : State) :
    exec (.fstore wd rs1 rs2 imm) len s =
      .ok ((fstoreValue s wd (s.getX rs1 + imm.signExtend 64) (s.getF rs2)).next len) := by
  cases wd <;> rfl

/-! ## The value loaded and the bytes stored -/

theorem nanbox_load (s : State) (a : BitVec 64) (wd : Width) (data : BitVec (8 * fWidth wd))
    (hd : MemBits s a (8 * fWidth wd) data) :
    (nan_box (n := (8 *i 8)) data : BitVec 64) = floadValue s wd a := by
  cases wd
  · have := MemBits.eq hd (MemBits.read32 s a); subst this; exact nan_box_32 _
  · have := MemBits.eq hd (MemBits.read64 s a); subst this; exact nan_box_64 _

theorem fstoreValue_ws (s : State) (wd : Width) (a v : BitVec 64) :
    WS s (fstoreValue s wd a v) a (fWidth wd) v := by
  cases wd
  · exact WS.trunc (n := 4) (by decide) (WS.write32 _ _ _)
  · exact WS.write64 _ _ _

theorem fstoreValue_fields (s : State) (wd : Width) (a v : BitVec 64) :
    (fstoreValue s wd a v).x = s.x ∧ (fstoreValue s wd a v).pc = s.pc ∧
      (fstoreValue s wd a v).f = s.f ∧ (fstoreValue s wd a v).fflags = s.fflags ∧
      (fstoreValue s wd a v).frm = s.frm := by
  cases wd <;> simp [fstoreValue, State.write64, State.write32, State.write16, State.write8]

/-! ## Execute-phase specifications -/

theorem execute_fload (wd : Width) (rd rs1 : Reg) (imm : BitVec 12) {dom : BitVec 64 → Prop}
    {s : State} {σ : SState} {m : BitVec 64} (h : R s σ) (he : Env σ) (hm : MemEnv σ)
    (hr : RMem dom s σ) (hms : σ.regs.get? mstatus = some m)
    (hacc : Access σ (s.getX rs1 + imm.signExtend 64) (fWidth wd) PMA.readable)
    (hdom : ∀ j < fWidth wd, dom (s.getX rs1 + imm.signExtend 64 + BitVec.ofNat 64 j)) :
    execute (.LOAD_FP (imm, rr rs1, fr rd, (fWidth wd : Int))) σ =
      .ok RETIRE_SUCCESS (fwriteD rd (floadValue s wd (s.getX rs1 + imm.signExtend 64)) m σ) := by
  obtain ⟨v, hv, hvb⟩ := vmem_read_ok h he hm rs1 (imm.signExtend 64) hacc _
    (rmem_bytes hr hacc.nowrap hdom)
  delta execute; dsimp only
  simp only [execute_LOAD_FP, Int.toNat_natCast, sign_extend, Sail.BitVec.signExtend, bind,
    EStateM.bind, LeanRV64D.assert, PreSail.assert]
  rw [if_pos ?hc]
  case hc => cases wd <;> decide
  simp only [EStateM.pure, pure, hv, nanbox_load s _ wd v hvb, RETIRE_SUCCESS]
  simp only [EStateM.bind, fr, wF_bits_eq hms, EStateM.pure]

theorem execute_fstore (wd : Width) (rs1 rs2 : Reg) (imm : BitVec 12) {s : State} {σ : SState}
    (h : R s σ) (hf : RF s σ) (he : Env σ) (hm : MemEnv σ)
    (hacc : Access σ (s.getX rs1 + imm.signExtend 64) (fWidth wd) PMA.writable) :
    ∃ M, execute (.STORE_FP (imm, fr rs2, rr rs1, (fWidth wd : Int))) σ =
      .ok RETIRE_SUCCESS { σ with mem := M } ∧
      ∀ n, M.get? n = if (s.getX rs1 + imm.signExtend 64).toNat ≤ n ∧
          n < (s.getX rs1 + imm.signExtend 64).toNat + fWidth wd
        then some ((s.getF rs2).extractLsb' (8 * (n - (s.getX rs1 + imm.signExtend 64).toNat)) 8)
        else σ.mem.get? n := by
  delta execute; dsimp only
  simp only [execute_STORE_FP, Int.toNat_natCast, sign_extend, Sail.BitVec.signExtend, bind,
    EStateM.bind, LeanRV64D.assert, PreSail.assert]
  rw [if_pos ?hc]
  case hc => cases wd <;> decide
  simp only [EStateM.pure, pure, rF_bits_of_fread (hf.f rs2)]
  obtain ⟨M, hM, hst⟩ := vmem_write_ok h he hm rs1 _ hacc
    (BitVec.setWidth (8 * fWidth wd)
      (Sail.BitVec.extractLsb (s.getF rs2) (↑(fWidth wd) * 8 - 1 : Int).toNat 0))
  refine ⟨M, by erw [hM]; rfl, fun n => ?_⟩
  rw [hst n]
  split
  · rename_i hr
    have hj : n - (s.getX rs1 + imm.signExtend 64).toNat < fWidth wd := by omega
    generalize n - (s.getX rs1 + imm.signExtend 64).toNat = j at hj ⊢
    congr 1
    have e : ((fWidth wd : Int) * 8 - 1).toNat = 8 * fWidth wd - 1 := by
      have : 1 ≤ fWidth wd := by cases wd <;> decide
      omega
    apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Sail.BitVec.extractLsb,
      BitVec.getLsbD_extractLsb, e]
    simp [ht, show 8 * j + t < 8 * fWidth wd by omega,
      show 8 * j + t < 8 * fWidth wd - 1 + 1 by omega]
  · rfl

/-! ## Lifting to Sail's execute-and-commit core -/

/-- `mstatus.MPRV = 0` (the `mstatus` part of `MemEnv`). -/
def MPRV0 (σ : SState) : Prop := ∃ m, σ.regs.get? mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1

theorem mstDirty_MPRV (m : BitVec 64) : _get_Mstatus_MPRV (mstDirty m) = _get_Mstatus_MPRV m := by
  simp only [mstDirty, _get_Mstatus_MPRV, Sail.BitVec.updateSubrange, Sail.BitVec.extractLsb,
    Sail.BitVec.updateSubrange', BitVec.extractLsb, extStatus_map_forwards]
  bv_decide

theorem MemEnv.frameFP {σ σ' : SState} (h : MemEnv σ) (hp : MPRV0 σ') (hf : SameCfgFP σ σ') :
    MemEnv σ' where
  mstatus := hp
  pmm := by rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pmm
  pmpcfg := by rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pmpcfg
  pmpaddr := by rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pmpaddr
  pma := by rw [hf _ rfl rfl (by decide) (by decide) (by decide) (by decide)]; exact h.pma

theorem MstStep.mprv0 {σ σ' : SState} (h : MPRV0 σ) (hs : MstStep σ σ') : MPRV0 σ' := by
  obtain ⟨m, hm, hz⟩ := h
  rcases hs m hm with h' | h'
  · exact ⟨m, h', hz⟩
  · exact ⟨mstDirty m, h', by rw [mstDirty_MPRV]; exact hz⟩

/-- `sailExecute` (and `sailExecute1`) around an `execute` step that keeps `nextPC` at the
fall-through address and retires in a state related (integer and FP registers) to `t` (with
`t.pc = s.pc`), keeping `FS ≠ Off` and changing `mstatus` at most by marking it FP-dirty, whose
memory map satisfies `P`. -/
theorem sailExecute_fpm {ins : instruction} {len : Int} {s t : State} {σ : SState} (h : R s σ)
    (hf : RF s σ) (he : Env σ) (hfe : FPEnv σ) (hm : MemEnv σ) (htpc : t.pc = s.pc)
    (P : Std.ExtHashMap Nat (BitVec 8) → Prop)
    (hx : ∀ σ1 : SState, R s σ1 → RF s σ1 → Env σ1 → FPEnv σ1 → MemEnv σ1 → SameCfg σ σ1 →
      σ1.mem = σ.mem → σ1.regs.get? nextPC = some (Sail.BitVec.addInt s.pc len) →
      ∃ σ2, execute ins σ1 = .ok RETIRE_SUCCESS σ2 ∧ R t σ2 ∧ RF t σ2 ∧ FSOn σ2 ∧ MstStep σ1 σ2 ∧
        SameCfgFP σ1 σ2 ∧ σ2.regs.get? nextPC = σ1.regs.get? nextPC ∧ P σ2.mem) :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R (t.next (BitVec.ofInt 64 len)) σ' ∧
      RF (t.next (BitVec.ofInt 64 len)) σ' ∧ Env σ' ∧ FPEnv σ' ∧ MemEnv σ' ∧ P σ'.mem ∧
      SameCfgFP σ σ' ∧ MstStep σ σ' ∧ sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  let σ1 : SState := { σ with regs := σ.regs.insert nextPC (Sail.BitVec.addInt s.pc len) }
  have hc1 : SameCfg σ σ1 := SameCfg.insert_nextPC σ _
  have hn1 : σ1.regs.get? nextPC = some (Sail.BitVec.addInt s.pc len) := by simp [σ1]
  have hm1 := hm.frame hc1
  obtain ⟨σ2, hx, h2, hf2, hfs2, hs2, hc2, hn2, hP⟩ :=
    hx σ1 (h.insert_other rfl (by decide) _) (hf.insert rfl (by decide) _) (he.frame hc1)
      (hfe.insert (by decide) (by decide) _) hm1 hc1 rfl hn1
  rw [hn1] at hn2
  have hcP : SameCfg σ2 { σ2 with regs := σ2.regs.insert PC (Sail.BitVec.addInt s.pc len) } :=
    SameCfg.insert_PC σ2 _
  have hcfg : SameCfgFP σ { σ2 with regs := σ2.regs.insert PC (Sail.BitVec.addInt s.pc len) } :=
    (hc1.toFP.trans hc2).trans hcP.toFP
  have hmst : MstStep σ { σ2 with regs := σ2.regs.insert PC (Sail.BitVec.addInt s.pc len) } :=
    ((MstStep.refl σ).of_eq (get_insert_ne (by decide) _)).trans
      (hs2.of_eq (get_insert_ne (by decide) _))
  have hp2 : MPRV0 σ2 := MstStep.mprv0 hm1.mstatus hs2
  refine ⟨{ σ2 with regs := σ2.regs.insert PC (Sail.BitVec.addInt s.pc len) }, ?_, ?_, ?_, ?_, ?_,
    ?_, hP, hcfg, hmst, ?_⟩
  · simp only [sailExecute, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hn2]
  · constructor
    · intro r
      rw [xread_insert_other r rfl]
      exact h2.x r
    · simp [Sail.BitVec.addInt, State.next, htpc]
  · exact (hf2.insert rfl (by decide) _).next _
  · exact he.frameFP hcfg
  · exact hfe.frame (hfs2.insert (by decide) _) hcfg
  · obtain ⟨m, hm2, hz⟩ := hp2
    exact hm.frameFP ⟨m, by rw [get_insert_ne (by decide)]; exact hm2, hz⟩ hcfg
  · simp only [sailExecute1, bind, EStateM.bind, readReg_of_get h.pc, LeanRV64D.writeReg,
      PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    simp only [σ1] at hx
    simp only [hx, pure, tick_pc]
    simp [RETIRE_SUCCESS, bind, EStateM.bind, LeanRV64D.writeReg, PreSail.writeReg, modify,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, LeanRV64D.readReg, PreSail.readReg,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hn2]

/-! ## Instruction-level refinement -/

/-- The Sail instruction for a user-model FP load or store; `none` for every other instruction. -/
noncomputable def toSailFPMem : Instr → Option instruction
  | .fload wd rd rs1 imm => some (.LOAD_FP (imm, rr rs1, fr rd, (fWidth wd : Int)))
  | .fstore wd rs1 rs2 imm => some (.STORE_FP (imm, fr rs2, rr rs1, (fWidth wd : Int)))
  | _ => none

/-- What an FP load or store needs of the Sail state (as `MemOk` for integer accesses). -/
def FPMemOk (dom : BitVec 64 → Prop) (s : State) (σ : SState) : Instr → Prop
  | .fload wd _ rs1 imm =>
    Access σ (s.getX rs1 + imm.signExtend 64) (fWidth wd) PMA.readable ∧
      ∀ j < fWidth wd, dom (s.getX rs1 + imm.signExtend 64 + BitVec.ofNat 64 j)
  | .fstore wd rs1 _ imm => Access σ (s.getX rs1 + imm.signExtend 64) (fWidth wd) PMA.writable
  | _ => True

/-- **Refinement of FP loads and stores.** `flw`/`fld`/`fsw`/`fsd`, at any (also misaligned)
address, are refined by Sail's `execute_LOAD_FP`/`execute_STORE_FP`: started in related states
(integer and FP registers, `fcsr`, memory on `dom`), Sail retires in related states and the
environment invariants `Env`, `FPEnv`, `MemEnv` are preserved. -/
theorem exec_refines_fpmem {i : Instr} {ins : instruction} (hi : toSailFPMem i = some ins)
    (len : Int) {dom : BitVec 64 → Prop} {s s' : State} {σ : SState} (h : R s σ) (hf : RF s σ)
    (he : Env σ) (hfe : FPEnv σ) (hm : MemEnv σ) (hr : RMem dom s σ) (hok : FPMemOk dom s σ i)
    (hs : exec i (BitVec.ofInt 64 len) s = .ok s') :
    ∃ σ', sailExecute ins len σ = .ok RETIRE_SUCCESS σ' ∧ R s' σ' ∧ RF s' σ' ∧ Env σ' ∧
      FPEnv σ' ∧ MemEnv σ' ∧ RMem dom s' σ' ∧ SameCfgFP σ σ' ∧ MstStep σ σ' ∧
      sailExecute1 ins len σ = .ok RETIRE_SUCCESS σ' := by
  cases i <;> simp only [toSailFPMem, reduceCtorEq, Option.some.injEq] at hi <;> subst hi
  case fload wd rd rs1 imm =>
    rw [exec_fload, Except.ok.injEq] at hs; subst hs
    obtain ⟨hacc, hdom⟩ := hok
    let t := s.setF rd (floadValue s wd (s.getX rs1 + imm.signExtend 64))
    obtain ⟨σ', hx, hR, hF, hE, hFE, hM, hP, hC, hS, hx1⟩ := sailExecute_fpm (t := t) h hf he hfe hm rfl
      (fun M => ∀ x, dom x → M.get? x.toNat = some (t.mem x))
      (fun σ1 h1 hf1 he1 hfe1 hm1 hc1 hmem1 _ => by
        obtain ⟨m, hms, hz⟩ := hm1.mstatus
        have I := (FInv.start h1 hf1 hfe1).fwriteD rd
          (floadValue s wd (s.getX rs1 + imm.signExtend 64)) hms
        refine ⟨_, execute_fload wd rd rs1 imm h1 he1 hm1
          (fun x hx => by rw [hmem1]; exact hr x hx) hms (hacc.frame hc1) hdom,
          I.x, I.f, I.env, I.mst, I.cfg, I.npc, ?_⟩
        intro x hx; rw [I.mem, hmem1]; exact hr x hx)
    exact ⟨σ', hx, hR, hF, hE, hFE, hM, hP, hC, hS, hx1⟩
  case fstore wd rs1 rs2 imm =>
    rw [exec_fstore, Except.ok.injEq] at hs; subst hs
    let t := fstoreValue s wd (s.getX rs1 + imm.signExtend 64) (s.getF rs2)
    obtain ⟨hx_, hpc_, hf_, hfl_, hfrm_⟩ := fstoreValue_fields s wd (s.getX rs1 + imm.signExtend 64)
      (s.getF rs2)
    obtain ⟨σ', hx, hR, hF, hE, hFE, hM, hP, hC, hS, hx1⟩ := sailExecute_fpm (t := t) h hf he hfe hm hpc_
      (fun M => ∀ x, dom x → M.get? x.toNat = some (t.mem x))
      (fun σ1 h1 hf1 he1 hfe1 hm1 hc1 hmem1 _ => by
        obtain ⟨M, hMx, hst⟩ := execute_fstore wd rs1 rs2 imm h1 hf1 he1 hm1 (hok.frame hc1)
        refine ⟨_, hMx, ⟨fun r => ?_, ?_⟩, ⟨fun r => ?_, ?_⟩, ⟨hfe1.mstatus⟩,
          MstStep.refl σ1, fun _ _ _ _ _ _ _ => rfl, rfl, ?_⟩
        · have : t.getX r = s.getX r := by unfold State.getX; rw [hx_]
          rw [this]; exact h1.x r
        · rw [hpc_]; exact h1.pc
        · have : t.getF r = s.getF r := by unfold State.getF; rw [show t.f = s.f from hf_]
          rw [this]; exact hf1.f r
        · have : fcsrOf t = fcsrOf s := by simp only [t, fcsrOf, hfl_, hfrm_]
          rw [this]; exact hf1.fcsr
        · rw [hmem1] at hst
          exact rmem_store hr hok.nowrap hst (fstoreValue_ws _ _ _ _))
    exact ⟨σ', hx, hR, hF, hE, hFE, hM, hP, hC, hS, hx1⟩

end RV64.User.SailRefine
