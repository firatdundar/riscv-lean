import RISCV.UserSail.Run

/-!
# The trap after `ecall` / `ebreak`

Where the user model stops with `ecall`/`ebreak`, Sail's `try_step` does not stop: it runs the
machine-mode trap handler (`exception_handler` → `exception_delegatee` → `trap_handler` →
`prepare_trap_vector`, then `set_next_pc`/`tick_pc`). `trap_ecall` / `trap_ebreak` give the exact
resulting Sail state (`TrapPost`):

* every register except `PC`, `nextPC`, `mcause`, `mstatus`, `mtval`, `mepc`, `minstret_increment`
  keeps its value (so `x1..x31` still agree with the user state, `minstret` is not bumped — a trap
  does not retire — `cur_privilege` stays M and `elp` stays 0), and memory is unchanged;
* `PC = mtvec &&& ~~~3` (the trap-vector base; an exception goes to the base in vectored mode too);
* `mcause = 11` (`ecall` from M) / `3` (`ebreak`), interrupt bit clear;
* `mepc = pc`; `mtval = 0` (`ecall`) / `pc` (`ebreak`, `software_breakpoint_writes_xtval`);
* `mstatus = trapMstatus mstatus`: `MPIE := MIE`, `MIE := 0`, `MPP := M`, and `MPELP := 0`
  (`Zicfilp` is supported, so the handler saves `elp` = 0), other bits unchanged (`trapMstatus_bits`).

Conditions beyond the step invariant (`TrapEnv`): `medeleg` exists (it is read, but from M-mode an
exception is never delegated below M, whatever `medeleg`/`Ext_S` say: `delegatee_M`), `mcause`
exists (updated in place), and `mtvec` exists in direct or vectored mode (mode 2/3 is
`internal_error` in Sail).
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine

set_option linter.unusedSimpArgs false

theorem csr_cb (name : String) (h : name = "mcause" ∨ name = "mtval" ∨ name = "mepc" ∨ name = "mstatus")
    (v : BitVec 64) (σ : SState) : csr_name_write_callback name v σ = .ok () σ := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem zicfilp_on : hartSupports extension.Ext_Zicfilp = true := by rw [hartSupports]

theorem delegatee_M {σ : SState} (he : Env σ) {dg : BitVec 64}
    (hdg : σ.regs.get? medeleg = some dg) (e : ExceptionType) :
    exception_delegatee e Privilege.Machine σ = .ok Privilege.Machine σ := by
  obtain ⟨b, hb⟩ := currentlyEnabled_S he
  simp only [exception_delegatee, bind, EStateM.bind, hb, readReg_of_get hdg, pure, EStateM.pure]
  split <;> simp [EStateM.bind, EStateM.pure, privLevel_to_bits, privLevel_bits_backwards, zopz0zI_u,
    Sail.BitVec.toNatInt]

/-- An exception (not an interrupt) traps to the `mtvec` base, in direct and in vectored mode. -/
theorem tvec_addr_exc {tv c : BitVec 64} (hmode : (_get_Mtvec_Mode tv).toNat < 2)
    (hc : c.getLsbD 63 = false) : tvec_addr tv c = some (tv &&& ~~~3#64) := by
  have : _get_Mtvec_Mode tv = 0#2 ∨ _get_Mtvec_Mode tv = 1#2 := by
    have := (_get_Mtvec_Mode tv).isLt
    rcases h : (_get_Mtvec_Mode tv).toNat with _ | _ | n
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
    · omega
  have hi : _get_Mcause_IsInterrupt c = 0#1 := by
    simp only [_get_Mcause_IsInterrupt, Sail.BitVec.extractLsb]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp at hj; subst hj; simpa [← BitVec.getLsbD_eq_getElem] using hc
  unfold tvec_addr
  have hb : _get_Mtvec_Base tv +++ 0#2 = tv &&& ~~~3#64 := by
    simp only [_get_Mtvec_Base, Sail.BitVec.extractLsb, HAppend.hAppend]
    bv_decide
  rcases this with h | h <;> simp [h, trapVectorMode_forwards, hi, hb]

/-- `mcause` after an exception with 6-bit code `x`: the interrupt bit cleared, the code zero-extended. -/
theorem mcause_val (c : BitVec 64) (x : BitVec 6) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange c 63 63 (bool_to_bit false)) 62 0
      (zero_extend (m := 63) x) = x.setWidth 64 := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zero_extend,
    Sail.BitVec.zeroExtend, bool_to_bit, bool_bit_forwards]
  bv_decide

theorem setWidth6_msb (x : BitVec 6) : (x.setWidth 64).getLsbD 63 = false := by
  simp [BitVec.getLsbD_setWidth]

/-! ## The trap -/

/-- `mstatus` after a machine-mode trap taken from machine mode with no landing pad expected:
`MPELP` (bit 41) `:= 0`, `MPIE` (bit 7) `:= MIE` (bit 3), `MIE := 0`, `MPP` (bits 12:11) `:= M`; every
other bit is kept (the last conjunct of `trapMstatus_bits`). -/
def trapMstatus (m : BitVec 64) : BitVec 64 :=
  (m &&& ~~~0x20000001888#64) ||| (((m >>> 3) &&& 1#64) <<< 7) ||| 0x1800#64

theorem trapMstatus_bits (m : BitVec 64) :
    (trapMstatus m).getLsbD 7 = m.getLsbD 3 ∧ (trapMstatus m).getLsbD 3 = false ∧
    (trapMstatus m).getLsbD 12 = true ∧ (trapMstatus m).getLsbD 11 = true ∧
    (trapMstatus m).getLsbD 41 = false ∧
    trapMstatus m &&& ~~~0x20000001888#64 = m &&& ~~~0x20000001888#64 := by
  unfold trapMstatus; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem mstatus_val (m : BitVec 64) :
    Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange m 41 41 0#1) 7 7
          (_get_Mstatus_MIE (Sail.BitVec.updateSubrange m 41 41 0#1))) 3 3 0#1)
      12 11 (privLevel_to_bits Privilege.Machine) = trapMstatus m := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', _get_Mstatus_MIE,
    Sail.BitVec.extractLsb, privLevel_to_bits, privLevel_bits_backwards, trapMstatus]
  bv_decide

/-- Registers the trap handler needs beyond the step invariant: `medeleg` (read by the delegation
check), `mcause` (updated in place) and an `mtvec` in direct or vectored mode. -/
structure TrapEnv (σ : SState) : Prop where
  medeleg : ∃ v, σ.regs.get? medeleg = some v
  mcause : ∃ v, σ.regs.get? mcause = some v
  mtvec : ∃ v, σ.regs.get? mtvec = some v ∧ (_get_Mtvec_Mode v).toNat < 2

/-- The Sail state `σ'` after `try_step` took, from `σ`, a machine-mode trap at `pc` with exception
code `cause` and trap value `tval`. -/
structure TrapPost (σ σ' : SState) (pc : BitVec 64) (cause : BitVec 6) (tval : BitVec 64) : Prop where
  /-- Every other register (all of `x1..x31`, `minstret`, `cur_privilege` = M, `elp` = 0, …) keeps its
  value. -/
  frame : ∀ reg, reg ≠ PC → reg ≠ nextPC → reg ≠ mcause → reg ≠ mstatus → reg ≠ mtval → reg ≠ mepc →
    reg ≠ minstret_increment → σ'.regs.get? reg = σ.regs.get? reg
  /-- Memory is untouched. -/
  mem : σ'.mem = σ.mem
  /-- The next instruction is fetched from the trap vector. -/
  newpc : ∃ tv, σ.regs.get? mtvec = some tv ∧ σ'.regs.get? PC = some (tv &&& ~~~3#64)
  mcause : σ'.regs.get? mcause = some (cause.setWidth 64)
  mepc : σ'.regs.get? mepc = some pc
  mtval : σ'.regs.get? mtval = some tval
  mstatus : ∃ m, σ.regs.get? mstatus = some m ∧ σ'.regs.get? mstatus = some (trapMstatus m)

theorem try_step_trap {σ : SState} (k : Nat) (he : Env σ) (hm : MemEnv σ) (hs : StepEnv σ)
    (ht : TrapEnv σ) {e : sync_exception} {pc : BitVec 64}
    (hrun : ∀ b : Bool, ∃ (ib : BitVec 32) (v : BitVec 64),
      run_hart_active k { σ with regs := σ.regs.insert minstret_increment b } =
      .ok (.Step_Execute (.Trap (Privilege.Machine, e, pc), ib))
        { σ with regs := (σ.regs.insert minstret_increment b).insert nextPC v }) :
    ∃ σ', try_step k false σ = .ok false σ' ∧
      TrapPost σ σ' pc (exceptionType_bits_forwards e.trap) (tval e.excinfo) := by
  obtain ⟨b, hb⟩ := should_inc_minstret_ok hs
  obtain ⟨ib, v, hrb⟩ := hrun b
  obtain ⟨dg, hdg⟩ := ht.medeleg
  obtain ⟨c, hc⟩ := ht.mcause
  obtain ⟨tv, htv, hmode⟩ := ht.mtvec
  obtain ⟨m, hm1, -⟩ := hm.mstatus
  let σ2 : SState := { σ with regs := (σ.regs.insert minstret_increment b).insert nextPC v }
  have g : ∀ reg, reg ≠ minstret_increment → reg ≠ nextPC → σ2.regs.get? reg = σ.regs.get? reg := by
    intro reg h1 h2
    simp only [σ2, Std.ExtDHashMap.get?_insert]
    simp [Ne.symm h1, Ne.symm h2]
  have he2 : Env σ2 := ⟨by rw [g _ (by decide) (by decide)]; exact he.priv,
    by rw [g _ (by decide) (by decide)]; exact he.misa,
    by rw [g _ (by decide) (by decide)]; exact he.seccfg⟩
  have hdel : exception_delegatee e.trap Privilege.Machine σ2 = .ok Privilege.Machine σ2 :=
    delegatee_M he2 (by rw [g _ (by decide) (by decide)]; exact hdg) e.trap
  simp only [σ2] at hdel
  have hact1 : ({ σ with regs := σ.regs.insert minstret_increment b } : SState).regs.get? hart_state =
      some (HartState.HART_ACTIVE ()) := by
    rw [Std.ExtDHashMap.get?_insert]; simp; exact hs.h_active
  generalize hT : try_step k false σ = r
  simp [try_step, bind, EStateM.bind, hb, ext_pre_step_hook, readReg_of_get he.priv,
    LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    readReg_of_get hact1, hrb, exception_handler, hdel, get_config_print_exception,
    get_config_print_interrupt, trap_handler, pure, EStateM.pure,
    zicfilp_on, zicfilp_preserve_elp_on_trap,
    LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
    Std.ExtDHashMap.get?_insert, hc, htv, hm1, hs.h_elp, he.priv, reset_elp, track_trap,
    long_csr_write_callback, csr_cb, prepare_trap_vector, set_next_pc, tick_pc, hs.h_active,
    get_config_rvfi, trapCause_is_interrupt, trapCause_bits_forwards, mcause_val, mstatus_val,
    tvec_addr_exc hmode (setWidth6_msb (exceptionType_bits_forwards e.trap))] at hT
  subst hT
  refine ⟨_, rfl, ?_, rfl, ⟨tv, htv, ?_⟩, ?_, ?_, ?_, ⟨m, hm1, ?_⟩⟩
  · intro reg h1 h2 h3 h4 h5 h6 h7
    simp only [Std.ExtDHashMap.get?_insert]
    by_cases hp : reg = cur_privilege
    · subst hp; simp [he.priv]
    by_cases hl : reg = elp
    · subst hl; simp [hs.h_elp, landing_pad_bits_backwards]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
      Ne.symm hp, Ne.symm hl]
  all_goals (simp only [Std.ExtDHashMap.get?_insert]; simp)

theorem TrapPost.xread_eq {σ σ' : SState} {pc tval : BitVec 64} {cause : BitVec 6}
    (h : TrapPost σ σ' pc cause tval) (r : BitVec 5) : xread r σ' = xread r σ := by
  have g := h.frame
  unfold xread
  split <;> first
    | rfl
    | exact g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem TrapPost.rmem {σ σ' : SState} {pc tval : BitVec 64} {cause : BitVec 6}
    (h : TrapPost σ σ' pc cause tval) {dom : BitVec 64 → Prop} {s : State} (hr : RMem dom s σ) :
    RMem dom s σ' := by
  unfold RMem; rw [h.mem]; exact hr

/-- The user-level exit: from a state satisfying the step invariant, where the user model stops with
`ecall`/`ebreak` (`hX` gives Sail's `Trap` for the decoded instruction), Sail's `try_step` runs the
machine-mode trap handler. -/
theorem trap_of_exit {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : Inv E dom s σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false)
    {D X : instruction} (hdec : SailDecodes E s D) (hruns : Runs D X) {e : sync_exception}
    (hX : ∀ σ', R s σ' → Env σ' → execute X σ' = .ok (.Trap (Privilege.Machine, e, s.pc)) σ') :
    ∃ σ', try_step k false σ = .ok false σ' ∧
      TrapPost σ σ' s.pc (exceptionType_bits_forwards e.trap) (tval e.excinfo) ∧
      (∀ r, xread r σ' = some (s.getX r)) ∧ RMem dom s σ' := by
  obtain ⟨h, he, hm, hs, hr, hEσ⟩ := hinv
  have hrun : ∀ b : Bool, ∃ (ib : BitVec 32) (v : BitVec 64),
      run_hart_active k { σ with regs := σ.regs.insert minstret_increment b } =
      .ok (.Step_Execute (.Trap (Privilege.Machine, e, s.pc), ib))
        { σ with regs := (σ.regs.insert minstret_increment b).insert nextPC v } := by
    intro b
    let σ1 : SState := { σ with regs := σ.regs.insert minstret_increment b }
    have hc1 : StepCfg σ σ1 := StepCfg.insert b (Or.inr rfl)
    obtain ⟨c0, hc0⟩ := hs.h_minstret
    have hmi1 : σ1.regs.get? minstret = some c0 := by
      simp only [σ1]; rw [Std.ExtDHashMap.get?_insert]; simp; exact hc0
    have hinv1 : Inv E dom s σ1 :=
      ⟨h.insert_other (reg := minstret_increment) rfl (by decide) b, he.sframe hc1, hm.sframe hc1,
        hs.sframe hc1 ⟨c0, hmi1⟩, hr, hE _ _ hEσ hc1⟩
    obtain ⟨ib, len, -, hx⟩ := exit_trap k hinv1 (hf.sframe hc1) hpc0 hdec hruns hX
    exact ⟨ib, _, hx⟩
  obtain ⟨σ', hts, hp⟩ := try_step_trap k he hm hs ht hrun
  exact ⟨σ', hts, hp, fun r => by rw [hp.xread_eq]; exact h.x r, hp.rmem hr⟩

/-- **`ecall` trap.** The user model stops with `.ecall`; Sail's `try_step` takes the machine-mode
environment-call trap: `mcause = 11`, `mepc = pc`, `mtval = 0`, `PC = mtvec` base, `mstatus` per
`trapMstatus`, everything else (integer registers, memory, `minstret`, …) unchanged. -/
theorem trap_ecall {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : Inv E dom s σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false)
    {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ecall, len)) {D : instruction}
    (hdec : SailDecodes E s D) (hruns : Runs D (.ECALL ())) :
    RV64.User.step s = .error .ecall ∧ ∃ σ', try_step k false σ = .ok false σ' ∧
      TrapPost σ σ' s.pc 11#6 0#64 ∧ (∀ r, xread r σ' = some (s.getX r)) ∧ RMem dom s σ' := by
  refine ⟨by simp [RV64.User.step, hfu, exec_ecall], ?_⟩
  exact trap_of_exit hE k hinv ht hf hpc0 hdec hruns (fun σ' h he => execute_ecall h he)

/-- **`ebreak` trap.** As `trap_ecall`, with `mcause = 3` and `mtval = pc`. -/
theorem trap_ebreak {E : SState → Prop} (hE : ∀ σ σ', E σ → StepCfg σ σ' → E σ')
    {dom : BitVec 64 → Prop} {s : State} {σ : SState} (k : Nat)
    (hinv : Inv E dom s σ) (ht : TrapEnv σ) (hf : FetchOk dom s σ) (hpc0 : s.pc.getLsbD 0 = false)
    {len : BitVec 64} (hfu : RV64.User.fetch s = some (.ebreak, len)) {D : instruction}
    (hdec : SailDecodes E s D) (hruns : Runs D (.EBREAK ())) :
    RV64.User.step s = .error .ebreak ∧ ∃ σ', try_step k false σ = .ok false σ' ∧
      TrapPost σ σ' s.pc 3#6 s.pc ∧ (∀ r, xread r σ' = some (s.getX r)) ∧ RMem dom s σ' := by
  refine ⟨by simp [RV64.User.step, hfu, exec_ebreak], ?_⟩
  exact trap_of_exit hE k hinv ht hf hpc0 hdec hruns (fun σ' h he => execute_ebreak h he)

end RV64.User.SailRefine
