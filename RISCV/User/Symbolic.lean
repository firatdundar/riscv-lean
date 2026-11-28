import RISCV.User.Call
import Std.Tactic.BVDecide
import Lean

/-!
# Symbolic execution of loaded machine code

This file provides `rv_sym`, a tactic that automatically drives `runUntil` over a function loaded in
memory, so that proving a compiled function correct no longer requires hand-written per-address
`fetch` lemmas or manual `runUntil_step` bookkeeping.

Given an entry state `s.callAt base code ra` (the function's bytes `code` placed at `base`, called
with return address `ra`), `rv_sym base code`:

* fetches and decodes each instruction from the concrete code bytes;
* executes `step` symbolically, keeping register *values* opaque (only the program counter and memory
  are tracked concretely);
* discharges the "program counter has not reached the return address" side conditions;
* case-splits on data-dependent branches; and
* stops when control returns to `ra`,

rewriting `runUntil ra n (s.callAt base code ra)` into `some <final state>`, with one goal per
control-flow path. The caller then states the post-conditions (return value, callee-saved registers,
memory) about that final state; `rv_regs` reduces register/pc/memory reads over it.

## Scope

`rv_sym` targets loop-free integer/bit-manipulation kernels whose control flow is determined by the
code (not by data): straight-line code and data-dependent `if`-branches. It does **not** handle loops
with a data-dependent trip count (those require loop invariants), indirect/computed jumps, system
calls, or floating-point equality goals.

## Usage

```
theorem my_kernel (s : State) (ra : BitVec 64) (hra : ValidRa ra) : ... := by
  obtain ⟨heven, hdist⟩ := hra     -- heven : ra &&& 1 = 0 ; hdist : <codelen> ≤ (ra - base).toNat
  rv_sym base code                  -- drives `runUntil` to the return; one goal per path
  -- goal(s): `∃ t, some <final state> = some t ∧ <postconditions>`
  refine ⟨_, rfl, ?_, ...⟩
  · rv_regs                         -- reduce register/pc/memory reads over the final state
```

`rv_sym base code` requires, in context: the evenness fact `ra &&& 1 = 0` and the distance bound
`<codelen> ≤ (ra - base).toNat` (both supplied by the usual `ValidRa`-style precondition). `base` and
`code` must be `def`s, with `base` a concrete numeral.
-/

namespace RV64.User

/-- One symbolic step of `runUntil`, given the next-instruction facts. -/
theorem runUntil_step' {target : BitVec 64} {n : Nat} {s s' : State}
    (hne : s.pc ≠ target) (hstep : step s = .ok s') :
    runUntil target (n + 1) s = runUntil target n s' := runUntil_step hne hstep

/-- Projection of the `pc` field of a `with pc := _` update (produced by `jal`/`jalr`/taken
branches). Lets register/memory reductions see through a return state. -/
@[simp] theorem State.pc_set_pc (s : State) (v : BitVec 64) :
    ({ s with pc := v } : State).pc = v := rfl

@[simp] theorem State.pc_set_mem (s : State) (v : BitVec 64) :
    ({ s with pc := v } : State).mem = s.mem := rfl

open Lean Lean.Meta Lean.Elab.Tactic

/-- Simp context that reduces `fetch s` to a closed term (memory reads resolve to code bytes);
the decode is finished by kernel reduction afterwards, which is far faster than simp here. -/
def fetchSimpContext (codeN : Name) : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let mut thms ← Meta.getSimpTheorems
  for n in [``fetch, ``State.read8, ``State.read16, ``State.read32, ``State.read64,
            ``loadCode, codeN] do
    thms := thms.addDeclToUnfoldCore n
  let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
    (congrTheorems := (← Meta.getSimpCongrTheorems))
  return (ctx, #[← Simp.getSimprocs])

/-- Minimal simp context: unfold `exec` only, so the resulting state keeps its structural
`setX`/`next`/`{· with pc := ·}` shape (keeping data ops like `evalOp` opaque, and letting the
projection lemmas reduce register/pc reads later). -/
def execSimpContext : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let thms := (({} : SimpTheorems)).addDeclToUnfoldCore ``exec
  let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[thms])
    (congrTheorems := (← Meta.getSimpCongrTheorems))
  return (ctx, #[])

/-- Discharger for `s.pc ≠ target`: peel the pc projections, reduce the resulting bit-vector
arithmetic (branch offsets appear as `signExtend`, which `bv_omega` cannot see through), then
`bv_omega` using the distance bound `<codelen> ≤ (ra - base).toNat`. -/
def neDischarge : TacticM Unit := do
  evalTactic (← `(tactic|
    (try simp only [RV64.User.State.next_pc, RV64.User.State.setX_pc, RV64.User.State.callAt_pc,
        RV64.User.State.getX_pc, RV64.User.State.pc_set_pc] at *);
    (try simp); bv_omega))

/-- Discharger for `s.pc = target` (control returned to `ra`): resolve `getX 1 → ra` and use the
evenness fact `ra &&& 1 = 0` via `bv_decide`. -/
def eqDischarge : TacticM Unit := do
  evalTactic (← `(tactic|
    (try simp (config := { decide := true }) only [RV64.User.State.next_pc,
        RV64.User.State.setX_pc, RV64.User.State.callAt_pc, RV64.User.State.getX_pc,
        RV64.User.State.getX_next, RV64.User.State.getX_setX, RV64.User.State.getX_callAt,
        RV64.User.State.pc_set_pc] at *); bv_decide))

/-- Result of symbolically executing one instruction from state `s`. -/
inductive StepResult
  /-- Straight-line: `hstep : step s = .ok next`. -/
  | straight (hstep : Expr) (next : Expr)
  /-- Data-dependent branch: `hite : step s = @ite α c inst a b`. -/
  | branch (hite : Expr) (α c inst a b : Expr)

/-- Symbolically execute one instruction: reduce `fetch s` to a concrete instruction (simp on the
memory structure, then kernel reduction), then reduce `exec`. -/
def computeStep (s : Expr) (codeN : Name) : MetaM StepResult := do
  let (fctx, fsp) ← fetchSimpContext codeN
  let fetchE ← mkAppM ``fetch #[s]
  let (rf, _) ← Meta.simp fetchE fctx fsp
  let hfRaw := rf.proof?.getD (← mkEqRefl fetchE)
  let red ← withTransparency .all <| reduce rf.expr          -- some (i, len)
  let hf ← mkExpectedTypeHint hfRaw (← mkEq fetchE red)
  let hsf ← mkAppM ``step_of_fetch #[hf]                     -- step s = exec i len s
  let execE := (← inferType hsf).appArg!
  let (ectx, esp) ← execSimpContext
  let (re, _) ← Meta.simp execE ectx esp
  let hePf := re.proof?.getD (← mkEqRefl execE)
  let hstep ← mkEqTrans hsf hePf                             -- step s = re.expr
  if re.expr.isAppOf ``ite then
    let a := re.expr.getAppArgs
    return .branch hstep a[0]! a[1]! a[2]! a[3]! a[4]!
  return .straight hstep re.expr.appArg!                     -- re.expr = `pure next`

/-- Rewrite `g`'s target using a `runUntil` step/stop equation. -/
def rewriteRunUntil (g : MVarId) (eqProof : Expr) : TacticM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let r ← g.rewrite tgt eqProof
  unless r.mvarIds.isEmpty do throwError "rv_sym: rewrite produced side goals"
  g.replaceTargetEq r.eNew r.eqProof

/-- Prove `s.pc ≠ target` in `g`'s context. -/
def proveNe (g : MVarId) (pcE target : Expr) : TacticM Expr := g.withContext do
  let hneMv ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ne #[pcE, target])
  let rem ← Lean.Elab.Tactic.run hneMv.mvarId! neDischarge
  unless rem.isEmpty do throwError "rv_sym: could not prove pc ≠ target"
  instantiateMVars hneMv

mutual

/-- Advance one straight-line step in goal `g`, then continue. Returns leftover goals. -/
partial def advanceStraight (g : MVarId) (codeN : Name) (depth : Nat)
    (target s pcE : Expr) (nLit : Expr) (hstep : Expr) : TacticM (List MVarId) := do
  let hne ← proveNe g pcE target
  let eqProof ← mkAppOptM ``runUntil_step'
    #[some target, some nLit, some s, none, some hne, some hstep]
  symLoopG (← rewriteRunUntil g eqProof) codeN (depth + 1)

/-- Drive `runUntil target _ s` to the return address in `g`. Returns the leftover goals, each with
`runUntil` reduced to `some <final state>`. -/
partial def symLoopG (g : MVarId) (codeN : Name) (depth : Nat) : TacticM (List MVarId) :=
  g.withContext do
  if depth > 200 then
    throwError "rv_sym: step limit reached (data-dependent loop, or the function never returns?)"
  let tgt ← instantiateMVars (← g.getType)
  let some ru := tgt.find? (·.isAppOf ``runUntil) | return [g]
  let args := ru.getAppArgs
  let target := args[0]!
  let fuel := args[1]!
  let s := args[args.size - 1]!
  let some fv ← getNatValue? (← whnf fuel) | throwError "rv_sym: fuel is not a literal: {fuel}"
  if fv == 0 then throwError "rv_sym: ran out of fuel"
  let nLit := mkNatLit (fv - 1)
  let pcE ← mkAppM ``State.pc #[s]
  -- (1) try to stop: pc = target
  let eqMv ← mkFreshExprSyntheticOpaqueMVar (← mkEq pcE target)
  let stopped ← tryCatch (do
    let rem ← Lean.Elab.Tactic.run eqMv.mvarId! eqDischarge
    if rem.isEmpty then
      let stopLem ← mkAppOptM ``runUntil_stop #[none, some nLit, some s, some (← instantiateMVars eqMv)]
      pure (some (← rewriteRunUntil g stopLem))
    else pure none)
    (fun _ => pure none)
  match stopped with
  | some g2 => return [g2]
  | none =>
  -- (2) step (straight-line, or split a data-dependent branch)
  match ← computeStep s codeN with
  | .straight hstep _ => advanceStraight g codeN depth target s pcE nLit hstep
  | .branch hite α c inst a b =>
    let (sp, sn) ← g.byCases c `hbr
    let gsPos ← sp.mvarId.withContext do
      let posEq ← mkAppOptM ``if_pos #[some c, some inst, some (mkFVar sp.fvarId), some α, some a, some b]
      advanceStraight sp.mvarId codeN depth target s pcE nLit (← mkEqTrans hite posEq)
    let gsNeg ← sn.mvarId.withContext do
      let negEq ← mkAppOptM ``if_neg #[some c, some inst, some (mkFVar sn.fvarId), some α, some a, some b]
      advanceStraight sn.mvarId codeN depth target s pcE nLit (← mkEqTrans hite negEq)
    return gsPos ++ gsNeg

end

/-- `rv_sym base code`: symbolically execute the function whose code bytes are `code`, loaded at
`base` (both `def`s, `base` a numeral), from a `State.callAt base code ra` entry, until it returns
to `ra`. Produces one goal per control-flow path, each with `runUntil` reduced to `some <final>`. -/
elab "rv_sym" baseName:ident codeName:ident : tactic => do
  evalTactic (← `(tactic| simp only [$baseName:ident, $codeName:ident] at *))
  replaceMainGoal (← symLoopG (← getMainGoal) codeName.getId 0)

/-- Reduce register / pc / memory reads over a final (symbolic) state to reads of the initial state.
Intended for the post-condition tail after `rv_sym`. -/
macro "rv_regs" : tactic =>
  `(tactic| simp [RV64.User.State.getX_pc, RV64.User.State.getX_next, RV64.User.State.getX_setX,
      RV64.User.State.getX_callAt, RV64.User.State.pc_set_pc, RV64.User.State.pc_set_mem])

end RV64.User
