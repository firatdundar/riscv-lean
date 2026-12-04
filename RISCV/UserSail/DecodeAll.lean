import RISCV.UserSail.Decode

/-!
# Decoding agreement for all words

`Decode` proves decoder agreement for one concrete word at a time (`decode_cert`). Here the word is
symbolic, and the results cover every word the user decoder accepts:

* `decode32_sail` — for all `w : BitVec 32` with `decode32 w = some i` and `UsesFP i = false`,
  Sail's `ext_decode w` succeeds (in any `DecEnv` state, without changing it) and `Matches` `i`.
* `decode16_sail` — the same for `decode16` / `ext_decode_compressed`.

`UsesFP` excludes F/D instructions and CSR accesses to `fflags`/`frm`/`fcsr`; those refine only the
patched Sail (`FP*` files) and are not covered here.

**Method.** `user_cases` splits the user decoder into its leaves; `fld_facts` turns each leaf's
conditions into known-bit facts `w.extractLsb' b k = c` (and refuted patterns). `sym_decode_all`
then symbolically evaluates Sail's decoder: a pattern test that disagrees with a known bit is
refuted by that single bit (`beq_false_of_bit`), a test inside a known range is confirmed
(`beq_true_of_sub`); both side conditions are closed Boolean computations checked by the kernel.
Tests the facts do not settle (register-field conditions such as `rd ≠ x0`, non-zero immediates)
go to a `bv_decide` oracle, and only failing that to a case split on a field or bit. `sym_match`
finally proves `Matches` from the heads of the two decoded instructions; compressed instructions go
through one `ExecuteAs` expansion (`sail_expand`) and field-wise bit-blasting (`c_fields`).

Build time: about 3 minutes for this file (both theorems), dominated by `bv_decide` calls.
-/

open LeanRV64D.Functions LeanRV64D.Defs LeanRV64D.Defs.Register Sail.ConcurrencyInterfaceV1

namespace RV64.User.SailRefine.DecodeAll

/-! ## Known-bit reasoning -/

/-- Side condition of `beq_false_of_bit`: bit `j` is known (from the fact) and differs from `lit`. -/
def bitCond {n : Nat} {w : BitVec n} (b k1 lo k2 : Nat) {c : BitVec k1}
    (_h : w.extractLsb' b k1 = c) (lit : BitVec k2) (j : Nat) : Bool :=
  decide (b ≤ j) && decide (j < b + k1) && decide (lo ≤ j) && decide (j < lo + k2) &&
    (c.getLsbD (j - b) != lit.getLsbD (j - lo))

/-- Side condition of `beq_true_of_sub`: the tested range lies inside the fact and agrees. -/
def subCond {n : Nat} {w : BitVec n} (b k1 lo k2 : Nat) {c : BitVec k1}
    (_h : w.extractLsb' b k1 = c) (lit : BitVec k2) : Bool :=
  decide (b ≤ lo) && decide (lo + k2 ≤ b + k1) && (c.extractLsb' (lo - b) k2 == lit)

theorem beq_false_of_bit {n : Nat} {w : BitVec n} {b k1 lo k2 : Nat} {c : BitVec k1}
    (h : w.extractLsb' b k1 = c) (lit : BitVec k2) (j : Nat)
    (hj : bitCond b k1 lo k2 h lit j = true) : (w.extractLsb' lo k2 == lit) = false := by
  simp only [bitCond, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hj
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hj
  rw [beq_eq_false_iff_ne]
  intro he
  apply h5
  have e1 := congrArg (fun x => x.getLsbD (j - b)) h
  have e2 := congrArg (fun x => x.getLsbD (j - lo)) he
  simp only [BitVec.getLsbD_extractLsb'] at e1 e2
  rw [← e1, ← e2]
  have q1 : b + (j - b) = j := by omega
  have q2 : lo + (j - lo) = j := by omega
  have q3 : j - b < k1 := by omega
  have q4 : j - lo < k2 := by omega
  simp [q1, q2, q3, q4]

theorem beq_true_of_sub {n : Nat} {w : BitVec n} {b k1 lo k2 : Nat} {c : BitVec k1}
    (h : w.extractLsb' b k1 = c) (lit : BitVec k2)
    (hj : subCond b k1 lo k2 h lit = true) : (w.extractLsb' lo k2 == lit) = true := by
  simp only [subCond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  rw [← h3, ← h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have : b + (lo - b + i) = lo + i := by omega
  simp [hi, this]; omega

theorem extract_merge {n : Nat} {w : BitVec n} {b k1 k2 : Nat} {c1 : BitVec k1} {c2 : BitVec k2}
    (h1 : w.extractLsb' b k1 = c1) (h2 : w.extractLsb' (b + k1) k2 = c2) :
    w.extractLsb' b (k2 + k1) = c2 ++ c1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases hk : i < k1
  · have e := congrArg (fun x => x.getLsbD i) h1
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] at e
    simp [hk, hi, e, BitVec.getLsbD_eq_getElem]
  · have e := congrArg (fun x => x.getLsbD (i - k1)) h2
    have q : i - k1 < k2 := by omega
    have : b + k1 + (i - k1) = b + i := by omega
    simp only [BitVec.getLsbD_extractLsb', q, decide_true, Bool.true_and, this] at e
    simp [hk, hi, e, BitVec.getLsbD_eq_getElem, q]

theorem beq_false_of_ne {k : Nat} {a b : BitVec k} (h : ¬ a = b) : (a == b) = false := by
  simpa using h

theorem bit0_of_ne {n : Nat} {w : BitVec n} {j : Nat} (h : ¬ w.extractLsb' j 1 = 1#1) :
    w.extractLsb' j 1 = 0#1 := by
  generalize w.extractLsb' j 1 = x at *
  revert x; decide

theorem eq_of_sub {n : Nat} {w : BitVec n} {b k1 lo k2 : Nat} {c : BitVec k1}
    (h : w.extractLsb' b k1 = c) (lit : BitVec k2)
    (hj : subCond b k1 lo k2 h lit = true) : w.extractLsb' lo k2 = lit :=
  eq_of_beq (beq_true_of_sub h lit hj)

theorem fld_eq_iff {n : Nat} (w : BitVec n) (hi lo v : Nat) :
    fld w.toNat hi lo = v ↔
      w.extractLsb' lo (hi + 1 - lo) = BitVec.ofNat (hi + 1 - lo) v ∧ v < 2 ^ (hi + 1 - lo) := by
  constructor
  · intro h
    subst h
    refine ⟨?_, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    apply BitVec.eq_of_toNat_eq
    simp [fld, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · rintro ⟨h, hv⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    simpa [fld, Nat.shiftRight_eq_div_pow] using this

theorem access_slice {n : Nat} (w : BitVec n) (lo k i : Nat) (hi : i < k) :
    Sail.BitVec.access (w.extractLsb' lo k) i = w.extractLsb' (lo + i) 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have : j = 0 := by omega
  subst this
  simp [Sail.BitVec.access, hi]

theorem access_slice2 {n : Nat} (w : BitVec n) (lo k lo2 k2 i : Nat) (hi : i < k2) (h2 : lo2 + i < k) :
    Sail.BitVec.access ((w.extractLsb' lo k).extractLsb' lo2 k2) i = w.extractLsb' (lo + (lo2 + i)) 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have : j = 0 := by omega
  subst this
  simp [Sail.BitVec.access, hi, h2, BitVec.getLsbD_extractLsb']

theorem bv1_cases {P : BitVec 1 → Prop} (h0 : P 0#1) (h1 : P 1#1) (x : BitVec 1) : P x := by
  have : x = 0#1 ∨ x = 1#1 := by bv_omega
  rcases this with rfl | rfl <;> assumption

theorem nat_or_eq_zero (a b : Nat) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a ≤ a ||| b := Nat.left_le_or
    have hb : b ≤ a ||| b := Nat.right_le_or
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem regidx_beq (a b : BitVec 5) : (regidx.Regidx a == regidx.Regidx b) = (a == b) := rfl

theorem whole_beq {n : Nat} {w lit : BitVec n} {v : Bool}
    (h : (w.extractLsb' 0 n == lit) = v) : (w == lit) = v := by
  have : w.extractLsb' 0 n = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rwa [this] at h

open Lean Meta Elab Tactic

/-- Unfold Sail's bit-vector helpers and register wrappers into core `BitVec` operations, so that
`bv_decide` can take over. -/
macro "sail_bv_simp" : tactic => `(tactic| (
  simp only [Sail.BitVec.extractLsb, Sail.BitVec.access, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, zreg, sp, ra, zero_extend, sign_extend, bne, regidx_beq,
    LeanRV64D.Functions.regidx_bit_width, ↓reduceIte, ite_false, if_false, Int.cast_ofNat_Int,
    Int.reduceSub, Int.reduceToNat, Nat.reduceSub, Nat.reduceAdd, regidx.Regidx.injEq] at *))

/-- Close `g` with tactic `tac`; `false` (and no change) if it fails. -/
def proveBy (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  try
    let gs ← Tactic.run g (Tactic.evalTactic tac)
    if gs.isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

/-- A proof of `p` by tactic `tac` in the current context, if it succeeds. -/
def proveTerm (p : Expr) (tac : TSyntax `tactic) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar p
  if ← proveBy m.mvarId! tac then return some (← instantiateMVars m) else return none

/-- Debugging switch: when `true`, `sym_decode_all` appends its evaluation trace (heads, stuck
conditions, oracle calls, case splits) to `sym_decode_all.log` in the working directory. Lean
captures stderr during elaboration, hence a file. -/
def symDebug : Bool := false

def dbgLog (m : String) : IO Unit :=
  IO.FS.withFile "sym_decode_all.log" .append fun h => h.putStrLn m

/-- A known-bits fact `pf : w.extractLsb' b k = c`, with `c`'s value. -/
structure Fact where
  pf : Expr
  b : Nat
  k : Nat
  c : Nat

/-- A refuted pattern `pf : ¬ w.extractLsb' b k = c`. -/
structure NegFact where
  pf : Expr
  b : Nat
  k : Nat
  c : Nat

/-- How to split when evaluation gets stuck. -/
inductive Split where
  /-- on `w.extractLsb' lo k = v` -/
  | eq (lo k v : Nat)
  /-- on bit `j` of `w` -/
  | bit (j : Nat)

structure Ctx where
  w : Expr
  pos : Array Fact
  neg : Array NegFact
  ce : Expr
  facts : Array Expr
  /-- Decided tests `pf : b = v` from the context (`b` zeta-reduced). -/
  bools : Array (Expr × Bool × Expr) := #[]
  /-- The test the evaluation got stuck on, if any. -/
  stuck : IO.Ref (Option Expr)

def natLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  if let some n := e.rawNatLit? <|> e.nat? then return some n
  let r ← Meta.reduce e
  return r.rawNatLit? <|> r.nat?

def bvVal? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  let ty ← whnfR (← inferType e)
  unless ty.isAppOfArity ``BitVec 1 do return none
  natLit? (mkApp2 (mkConst ``BitVec.toNat) ty.appArg! e)

/-- View `x` as `w.extractLsb' lo k` for the free variable `w`. -/
def asExtract? (w x : Expr) : MetaM (Option (Nat × Nat)) := do
  let x ← instantiateMVars x
  if x == w then
    let some n ← natLit? (← whnfR (← inferType w)).appArg! | return none
    return some (0, n)
  let fn := x.getAppFn; let args := x.getAppArgs
  if fn.isConstOf ``Sail.BitVec.extractLsb && args.size == 4 then
    unless args[1]! == w do return none
    let some hi ← natLit? args[2]! | return none
    let some lo ← natLit? args[3]! | return none
    return some (lo, hi - lo + 1)
  if fn.isConstOf ``BitVec.extractLsb && args.size == 4 then
    unless args[3]! == w do return none
    let some hi ← natLit? args[1]! | return none
    let some lo ← natLit? args[2]! | return none
    return some (lo, hi - lo + 1)
  if fn.isConstOf ``BitVec.extractLsb' && args.size == 4 then
    unless args[3]! == w do return none
    let some s ← natLit? args[1]! | return none
    let some k ← natLit? args[2]! | return none
    return some (s, k)
  return none

def boolTrue (p : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq p (mkConst ``Bool.true))

def litE (k v : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit k) (mkNatLit v)

/-- View `x` as `Sail.BitVec.access s i` for a (possibly nested) slice `s` of `w`: the bit `j` of
`w` it reads, and a proof of `x = w.extractLsb' j 1`. -/
def accessBit? (w x : Expr) : MetaM (Option (Nat × Expr)) := do
  let x ← instantiateMVars x
  unless x.isAppOfArity ``Sail.BitVec.access 3 do return none
  let s := x.getArg! 1
  let some i ← natLit? (x.getArg! 2) | return none
  let one := mkNatLit 1
  if let some (lo, k) ← asExtract? w s then
    unless i < k do return none
    let hi ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit k])
    let pf ← mkAppM ``access_slice #[w, mkNatLit lo, mkNatLit k, mkNatLit i, hi]
    let pf ← mkExpectedTypeHint pf (← mkEq x (← mkAppM ``BitVec.extractLsb' #[mkNatLit (lo + i), one, w]))
    return some (lo + i, pf)
  -- a slice of a slice
  let fn := s.getAppFn; let args := s.getAppArgs
  unless fn.isConstOf ``Sail.BitVec.extractLsb && args.size == 4 do return none
  let some (lo, k) ← asExtract? w args[1]! | return none
  let some hi2 ← natLit? args[2]! | return none
  let some lo2 ← natLit? args[3]! | return none
  let k2 := hi2 - lo2 + 1
  unless i < k2 && lo2 + i < k do return none
  let h1 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit k2])
  let h2 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit (lo2 + i), mkNatLit k])
  let pf ← mkAppM ``access_slice2
    #[w, mkNatLit lo, mkNatLit k, mkNatLit lo2, mkNatLit k2, mkNatLit i, h1, h2]
  let pf ← mkExpectedTypeHint pf
    (← mkEq x (← mkAppM ``BitVec.extractLsb' #[mkNatLit (lo + (lo2 + i)), one, w]))
  return some (lo + (lo2 + i), pf)

/-- Is bit `j` of `w` known? -/
def knownBit (pos : Array Fact) (j : Nat) : Bool :=
  pos.any fun f => f.b ≤ j && j < f.b + f.k

/-- Decide `x == lit` from the facts, for `x` an extraction of `w`. Returns the value and a proof of
`(w.extractLsb' lo k == lit) = value`; or the split to make. -/
def decideBEq (c : Ctx) (lo k2 lv : Nat) : MetaM (Except Split (Bool × Expr)) := do
  let lit' := litE k2 lv
  for f in c.pos do
    for j in [Nat.max f.b lo : Nat.min (f.b + f.k) (lo + k2)] do
      if (f.c >>> (j - f.b)) % 2 != (lv >>> (j - lo)) % 2 then
        let cond ← mkAppM ``bitCond
          #[mkNatLit f.b, mkNatLit f.k, mkNatLit lo, mkNatLit k2, f.pf, lit', mkNatLit j]
        let pf ← mkAppM ``beq_false_of_bit #[f.pf, lit', mkNatLit j, ← boolTrue cond]
        return .ok (false, pf)
  for f in c.pos do
    if f.b ≤ lo && lo + k2 ≤ f.b + f.k && (f.c >>> (lo - f.b)) % 2 ^ k2 == lv then
      let cond ← mkAppM ``subCond #[mkNatLit f.b, mkNatLit f.k, mkNatLit lo, mkNatLit k2, f.pf, lit']
      let pf ← mkAppM ``beq_true_of_sub #[f.pf, lit', ← boolTrue cond]
      return .ok (true, pf)
  for f in c.neg do
    if f.b == lo && f.k == k2 && f.c == lv then
      return .ok (false, ← mkAppM ``beq_false_of_ne #[f.pf])
  -- all tested bits known but scattered over several facts: split bit by bit is avoided by
  -- merging; otherwise split on the whole pattern
  return .error (.eq lo k2 lv)

/-- If extraction `x` (of `w`, at `lo`, width `k`) is covered by a fact, its value and a proof
`x = lit`. -/
def knownValue (c : Ctx) (x : Expr) (lo k : Nat) : MetaM (Option (Expr × Expr)) := do
  for f in c.pos do
    if f.b ≤ lo && lo + k ≤ f.b + f.k then
      let v := (f.c >>> (lo - f.b)) % 2 ^ k
      let lit' := litE k v
      let cond ← mkAppM ``subCond #[mkNatLit f.b, mkNatLit f.k, mkNatLit lo, mkNatLit k, f.pf, lit']
      let pf ← mkAppM ``eq_of_sub #[f.pf, lit', ← boolTrue cond]
      let pf ← mkExpectedTypeHint pf (← mkEq x lit')
      return some (lit', pf)
  return none

/-- `whnfD` with a heartbeat budget; returns `e` unchanged when the budget runs out. -/
def boundedWhnfD (e : Expr) : MetaM Expr := do
  let s ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 20000 * 1000 })
      (withCurrHeartbeats (whnfD e)))
    (fun _ => do s.restore; pure e)

/-- Is `s` syntactically an extraction (of some term)? -/
def isExtractApp (s : Expr) : Bool :=
  s.isAppOfArity ``Sail.BitVec.extractLsb 4 || s.isAppOfArity ``BitVec.extractLsb 4 ||
    s.isAppOfArity ``BitVec.extractLsb' 4

/-- The distinct extractions of `w` inside `e` (each shared subterm visited once), with their
ranges. -/
def extractsIn (w e : Expr) : MetaM (Array (Expr × Nat × Nat)) := do
  let out ← IO.mkRef (#[] : Array Expr)
  e.forEachWhere isExtractApp (fun s => out.modify (·.push s))
  let mut res := #[]
  for x in ← out.get do
    if let some (lo, k) ← asExtract? w x then res := res.push (x, lo, k)
  return res

/-- First extraction of `w` inside `e` that is fully known. -/
def findKnown (c : Ctx) (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  for (x, lo, k) in ← extractsIn c.w e do
    if let some (lit, pf) ← knownValue c x lo k then return some (x, lit, pf)
  return none

/-- A subterm `e` of a decoded result that is a constant function of known bits of `w`, with its
value `r` and a proof of `e = r`: a bare known slice of the word (not a register field, which sits
inside another extraction), or a non-constructor, non-bit-vector function applied to known
slices. -/
def findClosable (c : Ctx) (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let exts ← extractsIn c.w e
  -- slices nested inside another extraction (register fields)
  let mut nested : Array Expr := #[]
  for (x, _, _) in exts do
    for a in x.getAppArgs do
      if isExtractApp a then nested := nested.push a
  for (x, lo, k) in exts do
    if nested.contains x then continue
    if (← asExtract? c.w x).isNone then continue
    -- only bare slices whose parent is not an extraction: check it is not itself nested
    if let some (lit, pf) ← knownValue c x lo k then
      -- skip slices that are the argument of a non-extraction function (handled below)
      let parents ← IO.mkRef (#[] : Array Expr)
      e.forEachWhere (fun s => s.isApp && s.getAppArgs.contains x) (fun s => parents.modify (·.push s))
      if (← parents.get).all (fun p => p.getAppFn.isConst && (p.getAppFn.constName?.map
          (fun n => n.isPrefixOf ``Prod || n == ``Prod.mk) |>.getD false)) then
        return some (x, lit, pf)
  -- functions applied directly to a known slice
  let cands ← IO.mkRef (#[] : Array Expr)
  e.forEachWhere (fun s => s.isApp && s.getAppFn.isConst && !isExtractApp s &&
      s.getAppArgs.any isExtractApp) (fun s => cands.modify (·.push s))
  for cand in ← cands.get do
    if ← isConstructorApp cand then continue
    let ty ← whnfR (← inferType cand)
    if ty.isAppOf ``BitVec then continue
    let some (x, lit, hx) ← findKnown c cand | continue
    let abst ← kabstract cand x
    unless abst.hasLooseBVars do continue
    let e1 := abst.instantiate1 lit
    if e1.hasFVar then continue
    let r ← whnfD e1
    if !r.hasFVar && r.getAppFn.isConst && (← isConstructorApp r) then
      let motive := Lean.mkLambda `z .default (← inferType x) abst
      let pf ← mkExpectedTypeHint (← mkCongrArg motive hx) (← mkEq cand r)
      return some (cand, r, pf)
  return none

/-- Replace every closable subterm of `v` (see `findClosable`) by its value; returns the new term
and a proof that it equals `v`. -/
def closeKnown (c : Ctx) (v : Expr) : MetaM (Expr × Expr) := do
  let mut cur := v
  let mut pf ← mkEqRefl v
  for _ in [0:16] do
    let some (e, r, he) ← findClosable c cur | break
    let abst ← kabstract cur e
    unless abst.hasLooseBVars do break
    let motive := Lean.mkLambda `z .default (← inferType e) abst
    let next := abst.instantiate1 r
    pf ← mkEqTrans pf (← mkExpectedTypeHint (← mkCongrArg motive he) (← mkEq cur next))
    cur := next
  return (cur, pf)

/-- Substitute known extractions in Boolean `b` and reduce to a literal. -/
def substEval (c : Ctx) (b : Expr) : MetaM (Option (Bool × Expr)) := do
  let mut cur := b
  let mut pf ← mkEqRefl b
  for _ in [0:8] do
    let some (x, lit, hx) ← findKnown c cur | break
    let abst ← kabstract cur x
    unless abst.hasLooseBVars do break
    let motive := Lean.mkLambda `z .default (← inferType x) abst
    let step ← mkCongrArg motive hx
    let next := abst.instantiate1 lit
    pf ← mkEqTrans pf (← mkExpectedTypeHint step (← mkEq cur next))
    cur := next
    let r ← if cur.hasFVar then boundedWhnfD cur else whnfD cur
    for (v, n) in [(true, ``Bool.true), (false, ``Bool.false)] do
      if r.isConstOf n then
        let fin ← mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur (mkConst n))
        return some (v, ← mkEqTrans pf fin)
  return none

/-- The first not-yet-known bit of an extraction of `w` inside `e`. -/
def findUnknownBit (c : Ctx) (e : Expr) : MetaM (Option Nat) := do
  for (x, lo, k) in ← extractsIn c.w e do
    if x == c.w then continue
    for j in [lo : lo + k] do
      if !knownBit c.pos j then return some j
  return none

open RV64.User.SailRefine in
/-- `evalBool` of `Decode`, extended with tests on the symbolic word `w`. -/
partial def evalBoolS (c : Ctx) (b : Expr) : MetaM (Except Split (Option (Bool × Expr))) := do
  let b ← instantiateMVars b
  let b ← zetaReduce b.consumeMData
  for (l, v, pf) in c.bools do
    if l == b then return .ok (some (v, pf))
  let fn := b.getAppFn
  let args := b.getAppArgs
  if fn.isConstOf ``Bool.and && args.size == 2 then
    let x := args[0]!; let y := args[1]!
    match ← evalBoolS c y with
    | .error s =>
      -- try to refute through the left conjunct first
      match ← evalBoolS c x with
      | .ok (some (false, px)) => return .ok (some (false, mkApp3 (mkConst ``and_eval_l) x y px))
      | _ => return .error s
    | .ok (some (false, py)) => return .ok (some (false, mkApp3 (mkConst ``and_eval_r) x y py))
    | .ok ry =>
      match ← evalBoolS c x with
      | .error s => return .error s
      | .ok none => return .ok none
      | .ok (some (bx, px)) =>
        if !bx then return .ok (some (false, mkApp3 (mkConst ``and_eval_l) x y px))
        match ry with
        | some (true, py) => return .ok (some (true, mkApp4 (mkConst ``and_eval_tt) x y px py))
        | _ => return .ok none
  if fn.isConstOf ``Bool.or && args.size == 2 then
    let x := args[0]!; let y := args[1]!
    match ← evalBoolS c y with
    | .error s =>
      match ← evalBoolS c x with
      | .ok (some (true, px)) => return .ok (some (true, mkApp3 (mkConst ``or_eval_l) x y px))
      | _ => return .error s
    | .ok (some (true, py)) => return .ok (some (true, mkApp3 (mkConst ``or_eval_r) x y py))
    | .ok ry =>
      match ← evalBoolS c x with
      | .error s => return .error s
      | .ok none => return .ok none
      | .ok (some (bx, px)) =>
        if bx then return .ok (some (true, mkApp3 (mkConst ``or_eval_l) x y px))
        match ry with
        | some (false, py) => return .ok (some (false, mkApp4 (mkConst ``or_eval_ff) x y px py))
        | _ => return .ok none
  if fn.isConstOf ``Bool.not && args.size == 1 then
    let x := args[0]!
    match ← evalBoolS c x with
    | .ok (some (bx, px)) =>
      return .ok (some (!bx, mkApp2 (mkConst (if bx then ``not_eval_t else ``not_eval_f)) x px))
    | r => return r
  if fn.isConstOf ``BEq.beq && args.size == 4 then
    if let some (lo, k2) ← asExtract? c.w args[2]! then
      if let some lv ← bvVal? args[3]! then
        match ← decideBEq c lo k2 lv with
        | .ok (v, pf) =>
          let vE := mkConst (if v then ``Bool.true else ``Bool.false)
          let pf ← if (← instantiateMVars args[2]!) == c.w then mkAppM ``whole_beq #[pf] else pure pf
          return .ok (some (v, ← mkExpectedTypeHint pf (← mkEq b vE)))
        | .error s => do c.stuck.set (some b); return .error s
    -- one bit of a (nested) slice of the word
    if let some (j, hacc) ← accessBit? c.w args[2]! then
      if let some lv ← bvVal? args[3]! then
        match ← decideBEq c j 1 lv with
        | .ok (v, pf) =>
          let vE := mkConst (if v then ``Bool.true else ``Bool.false)
          let lit := args[3]!
          let motive ← withLocalDeclD `z (← inferType args[2]!) fun z => do
            mkLambdaFVars #[z] (← mkAppM ``BEq.beq #[z, lit])
          let step ← mkCongrArg motive hacc
          let pf ← mkEqTrans step (← mkExpectedTypeHint pf
            (← mkEq (mkApp motive (← mkAppM ``BitVec.extractLsb' #[mkNatLit j, mkNatLit 1, c.w])) vE))
          return .ok (some (v, ← mkExpectedTypeHint pf (← mkEq b vE)))
        | .error s => do c.stuck.set (some b); return .error s
  if fn.isConstOf ``ceB then
    for f in c.facts do
      let some (_, l, r) := (← instantiateMVars (← inferType f)).eq? | continue
      if ← isDefEq l b then
        let r ← whnfD r
        if r.isConstOf ``Bool.true then return .ok (some (true, f))
        if r.isConstOf ``Bool.false then return .ok (some (false, f))
    return .ok none
  -- an open test is first decided from the known bits; unfolding it is a bounded fallback, since
  -- unfolding arithmetic on the symbolic word can be very expensive (for the kernel too)
  if b.hasFVar then
    if let some r ← substEval c b then return .ok (some r)
  let b' ← if b.hasFVar then boundedWhnfD b else whnfD b
  if b'.isConstOf ``Bool.true then
    return .ok (some (true, ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b (mkConst ``Bool.true))))
  if b'.isConstOf ``Bool.false then
    return .ok (some (false, ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b (mkConst ``Bool.false))))
  -- a test that depends on one unknown bit but has the same value for both
  if b.hasFVar then
    for (x, lo, k) in ← extractsIn c.w b do
      unless k == 1 && !knownBit c.pos lo do continue
      let abst ← kabstract b x
      unless abst.hasLooseBVars do continue
      let b0 := abst.instantiate1 (litE 1 0)
      let b1 := abst.instantiate1 (litE 1 1)
      let r0 ← if b0.hasFVar then boundedWhnfD b0 else whnfD b0
      let r1 ← if b1.hasFVar then boundedWhnfD b1 else whnfD b1
      for (v, n) in [(true, ``Bool.true), (false, ``Bool.false)] do
        if r0.isConstOf n && r1.isConstOf n then
          let motive ← withLocalDeclD `z (mkApp (mkConst ``BitVec) (mkNatLit 1)) fun z => do
            mkLambdaFVars #[z] (← mkEq (abst.instantiate1 z) (mkConst n))
          let pf ← mkAppOptM ``bv1_cases #[motive, ← mkEqRefl (mkConst n), ← mkEqRefl (mkConst n), x]
          return .ok (some (v, ← mkExpectedTypeHint pf (← mkEq b (mkConst n))))
  if let some j ← findUnknownBit c b then
    if symDebug then dbgLog s!"stuck bool (bit {j}): {← ppExpr b}"
    c.stuck.set (some b); return .error (.bit j)
  return .ok none

open RV64.User.SailRefine in
/-- `sailEval` of `Decode` over a symbolic word; returns the split to make when stuck. -/
partial def symEval (c : Ctx) (g : MVarId) : MetaM (Option Split) := do
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := t.eq? | throwError "sym_eval: not an equation{indentExpr t}"
  let .app P σ := lhs | throwError "sym_eval: lhs not an application{indentExpr lhs}"
  if symDebug then dbgLog s!"head< {P.getAppFn.constName?}"
  let P ← sailHead P
  if symDebug then dbgLog s!"head> {P.getAppFn.constName?} {(P.getAppArgs[4]?).bind (·.getAppFn.constName?)}"
  let fn := P.getAppFn
  let args := P.getAppArgs
  if fn.isConstOf ``Bind.bind && args.size == 6 then
    let A := args[4]!; let k := args[5]!
    let α := args[2]!
    let x ← mkFreshExprMVar α
    let resTy ← whnfD (← inferType (.app A σ))
    let okx := mkAppN (mkConst ``EStateM.Result.ok resTy.getAppFn.constLevels!)
      (resTy.getAppArgs ++ #[x, σ])
    let hA ← mkFreshExprMVar (← mkEq (.app A σ) okx)
    if let some s ← symEval c hA.mvarId! then return some s
    let x ← instantiateMVars x
    let rest ← mkFreshExprMVar (← mkEq (.app (.app k x) σ) rhs)
    let pf ← mkEqTrans (mkAppN (mkConst ``bind_ok) #[α, args[3]!, A, k, σ, x, hA]) rest
    unless ← assignChecked g pf do throwError "sym_eval: bind step failed"
    symEval c rest.mvarId!
  else if fn.isConstOf ``Pure.pure && args.size == 4 then
    let v := args[3]!
    let v' ← whnfD v
    let v' := if v'.getAppFn.isConst && (← isConstructorApp v') then v' else v
    let (v', hv) ← closeKnown c v'
    let hv ← mkExpectedTypeHint hv (← mkEq v v')
    let pf ← mkAppM ``pure_ok #[σ, hv]
    unless ← assignChecked g pf do
      throwError "sym_eval: result mismatch{indentExpr v'}\nexpected{indentExpr rhs}"
    return none
  else if fn.isConstOf ``currentlyEnabled then
    let pf := mkApp c.ce args[0]!
    unless ← assignChecked g pf do throwError "sym_eval: currentlyEnabled step failed"
    return none
  else if (fn.isConstOf ``ite) && args.size ≥ 5 then
    let cnd := args[1]!
    let some (_, b, tr) := cnd.eq? | throwError "sym_eval: stuck condition{indentExpr cnd}"
    unless tr.isConstOf ``Bool.true do throwError "sym_eval: stuck condition{indentExpr cnd}"
    let (lit, pb) ← match ← evalBoolS c b with
      | .error s => do
        if symDebug then dbgLog s!"ITE COND: {← ppExpr b}"
        pure ()
        return some s
      | .ok none => throwError "sym_eval: cannot evaluate{indentExpr b}\nfacts {c.pos.map (fun f => (f.b, f.k, f.c))} w {c.w} {repr (← instantiateMVars b).getAppFn}"
      | .ok (some r) => pure r
    let lvl ← getLevel args[0]!
    let (branch, eqPf) :=
      if lit then
        (args[3]!, mkAppN (mkConst ``if_pos [lvl]) #[cnd, args[2]!, pb, args[0]!, args[3]!, args[4]!])
      else
        (args[4]!, mkAppN (mkConst ``if_neg [lvl]) #[cnd, args[2]!,
          mkApp2 (mkConst ``ne_true_of_false) b pb, args[0]!, args[3]!, args[4]!])
    let rest ← mkFreshExprMVar (← mkEq (mkAppN branch (args[5:].toArray.push σ)) rhs)
    let pf ← mkEqTrans (← mkCongrFun (mkAppN eqPf #[]) σ) rest
    unless ← assignChecked g pf do throwError "sym_eval: ite step failed"
    symEval c rest.mvarId!
  else
    if let some (x, lit, hx) ← findKnown c P then
      let abst ← kabstract P x
      if abst.hasLooseBVars then
        let motive := Lean.mkLambda `z .default (← inferType x) (.app abst σ)
        let P' := abst.instantiate1 lit
        let step ← mkExpectedTypeHint (← mkCongrArg motive hx) (← mkEq (.app P σ) (.app P' σ))
        let rest ← mkFreshExprMVar (← mkEq (.app P' σ) rhs)
        unless ← assignChecked g (← mkEqTrans step rest) do
          throwError "sym_eval: substitution step failed"
        return ← symEval c rest.mvarId!
    if let some j ← findUnknownBit c P then return some (.bit j)
    throwError "sym_eval: stuck at{indentExpr P}"

/-- Collect the known-bits facts about `w` from the local context, merging adjacent ones. -/
def collectFacts (w : Expr) : MetaM (Array Fact × Array NegFact) := do
  let mut pos : Array Fact := #[]
  let mut neg : Array NegFact := #[]
  -- hypotheses, with conjunctions split
  let mut hyps : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    hyps := hyps.push (d.toExpr, ← instantiateMVars d.type)
  let mut i := 0
  while i < hyps.size do
    let (pf, t) := hyps[i]!
    i := i + 1
    if let some (a, b) := t.app2? ``And then
      hyps := hyps.push (mkApp3 (mkConst ``And.left) a b pf, a)
      hyps := hyps.push (mkApp3 (mkConst ``And.right) a b pf, b)
      continue
    if let some p := t.not? then
      let some (_, l, r) := p.eq? | continue
      unless l.getAppFn.isConstOf ``BitVec.extractLsb' do continue
      let some (b, k) ← asExtract? w l | continue
      let some c ← bvVal? r | continue
      neg := neg.push { pf, b, k, c }
      continue
    let some (_, l, r) := t.eq? | continue
    unless l.getAppFn.isConstOf ``BitVec.extractLsb' do continue
    let some (b, k) ← asExtract? w l | continue
    let some c ← bvVal? r | continue
    pos := pos.push { pf, b, k, c }
  -- merge adjacent facts until nothing changes
  let mut changed := true
  while changed do
    changed := false
    for f1 in pos do
      for f2 in pos do
        if f1.b + f1.k == f2.b then
          let b := f1.b; let k := f1.k + f2.k
          unless pos.any (fun f => f.b ≤ b && b + k ≤ f.b + f.k) do
            let pf ← mkAppM ``extract_merge #[f1.pf, f2.pf]
            pos := pos.push { pf, b, k := f2.k + f1.k, c := f2.c <<< f1.k ||| f1.c }
            changed := true
  return (pos, neg)

/-- Bound on nested splits, to fail fast on a blowup. -/
def maxSplits : Nat := 12

open RV64.User.SailRefine in
/-- Solve `∃ ins, P w σ = .ok ins σ ∧ M ins` by symbolic evaluation, splitting on the bits of `w`
where Sail's decoder depends on bits that are not yet known. `k` closes each `M ins`. -/
partial def solve (w h : Expr) (k : MVarId → TacticM Unit) (path : List String) (g : MVarId) :
    TacticM Unit :=
  g.withContext do
  if path.length > maxSplits then throwError "sym_decode_all: too many splits {path.reverse}"
  let (pos, neg) ← collectFacts w
  let ce ← mkAppM ``ce_eq #[← mkAppM ``DecEnv.regs #[h]]
  let facts ← decEnvFacts.mapM fun n => mkAppM n #[h]
  let mut bools := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (ty, l, r) := (← instantiateMVars d.type).eq? | continue
    unless ty.isConstOf ``Bool && l.containsFVar w.fvarId! do continue
    if r.isConstOf ``Bool.true then bools := bools.push (← zetaReduce l, true, d.toExpr)
    else if r.isConstOf ``Bool.false then bools := bools.push (← zetaReduce l, false, d.toExpr)
  let c : Ctx := { w, pos, neg, ce, facts, bools, stuck := ← IO.mkRef none }
  -- a branch whose known bits contradict a refuted pattern is impossible
  for nf in neg do
    if let some (_, hx) ← knownValue c
        (← mkAppM ``BitVec.extractLsb' #[mkNatLit nf.b, mkNatLit nf.k, w]) nf.b nf.k then
      let some (_, _, lit) := (← inferType hx).eq? | continue
      if (← bvVal? lit) == some nf.c then
        let negTy ← inferType nf.pf
        let some p := negTy.not? | continue
        let hx ← mkExpectedTypeHint hx p
        g.assign (← mkAppOptM ``absurd #[p, ← g.getType, hx, nf.pf])
        return
  -- a small field whose other values are all refuted has the remaining value
  for nf in neg do
    if nf.k > 3 || (pos.any fun f => f.b ≤ nf.b && nf.b + nf.k ≤ f.b + f.k) then continue
    let excluded := (neg.filter fun n => n.b == nf.b && n.k == nf.k).map (·.c)
    let rest := (List.range (2 ^ nf.k)).filter (fun v => !excluded.contains v)
    match rest with
    | [] =>
      if ← proveBy g (← `(tactic| bv_decide)) then return
    | [v] =>
      let p ← mkEq (← mkAppM ``BitVec.extractLsb' #[mkNatLit nf.b, mkNatLit nf.k, w]) (litE nf.k v)
      if let some pf ← proveTerm p (← `(tactic| bv_decide)) then
        let (_, g') ← g.note `hfield pf
        return ← solve w h k path g'
    | _ => pure ()
  let t ← whnfR (← instantiateMVars (← g.getType))
  let some (α, body) := t.app2? ``Exists | throwError "solve: not an ∃ goal"
  let ins ← mkFreshExprMVar α
  let conj := (body.beta #[ins])
  let some (eqT, mT) := conj.app2? ``And | throwError "solve: not a conjunction"
  let g1 ← mkFreshExprMVar eqT
  let saved ← saveState
  match ← symEval c g1.mvarId! with
  | none =>
    let g2 ← mkFreshExprMVar (← instantiateMVars mT)
    g.assign (mkApp4 (mkConst ``Exists.intro [← getLevel α]) α body (← instantiateMVars ins) (← mkAppM ``And.intro #[g1, g2]))
    k g2.mvarId!
  | some s =>
    saved.restore
    -- decide the stuck test from the known bits with a SAT call before splitting on it
    if let some b ← c.stuck.get then
      if (← extractsIn w b).any (fun (_, lo, k) => (List.range k).any (fun i => !knownBit pos (lo + i)))
          && !(bools.any fun (l, _, _) => l == b) then
        for (v, n) in [(true, ``Bool.true), (false, ``Bool.false)] do
          if let some pf ← proveTerm (← mkEq b (mkConst n))
              (← `(tactic| ((try sail_bv_simp); bv_decide))) then
            let (_, g') ← g.note `htest pf
            if symDebug then dbgLog s!"oracle {v}"
            return ← solve w h k path g'
    if symDebug then
      dbgLog s!"split {match s with | .eq lo k v => s!"[{lo}+{k}]={v}" | .bit j => s!"b{j}"} at {path.reverse}"
    match s with
    | .eq lo k2 v =>
      let p ← mkEq (← mkAppM ``BitVec.extractLsb' #[mkNatLit lo, mkNatLit k2, w]) (litE k2 v)
      let (s1, s2) ← g.byCases p `hs
      solve w h k (s!"[{lo}+{k2}]={v}" :: path) s1.mvarId
      solve w h k (s!"[{lo}+{k2}]≠{v}" :: path) s2.mvarId
    | .bit j =>
      let p ← mkEq (← mkAppM ``BitVec.extractLsb' #[mkNatLit j, mkNatLit 1, w]) (litE 1 1)
      let (s1, s2) ← g.byCases p `hb
      solve w h k (s!"b{j}=1" :: path) s1.mvarId
      let g2 ← s2.mvarId.withContext do
        let (_, g2) ← s2.mvarId.note `hb0 (← mkAppM ``bit0_of_ne #[mkFVar s2.fvarId])
        pure g2
      solve w h k (s!"b{j}=0" :: path) g2

/-- `sym_decode_all w, h` proves `∃ ins, ext_decode w σ = .ok ins σ ∧ M ins` for a symbolic word
`w` whose known bits are local facts, from `h : DecEnv σ`, splitting where needed; each remaining
`M ins` is left as a goal. -/
elab "sym_decode_all " w:term "," h:term : tactic => withMainContext do
  let w ← elabTerm w none
  let h ← elabTerm h none
  let g ← getMainGoal
  let out ← IO.mkRef (#[] : Array MVarId)
  solve w h (fun g => out.modify (·.push g)) [] g
  replaceMainGoal (← out.get).toList

theorem testBit_fld (x hi lo i : Nat) :
    (fld x hi lo).testBit i = (decide (i < hi + 1 - lo) && x.testBit (lo + i)) := by
  simp [fld, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem ofNat_fld {n : Nat} (w : BitVec n) (hi lo k : Nat) (h : hi + 1 - lo = k) :
    BitVec.ofNat k (fld w.toNat hi lo) = w.extractLsb' lo k := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp [fld, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem immS_bv (w : BitVec 32) :
    BitVec.ofNat 12 (fld w.toNat 31 25 * 32 + fld w.toNat 11 7) =
      w.extractLsb' 25 7 ++ w.extractLsb' 7 5 := by
  have hb : fld w.toNat 11 7 < 2 ^ 5 := by simp only [fld]; omega
  have e : fld w.toNat 31 25 * 32 + fld w.toNat 11 7 = 2 ^ 5 * fld w.toNat 31 25 ||| fld w.toNat 11 7 := by
    rw [← Nat.two_pow_add_eq_or_of_lt hb]; omega
  rw [e]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain _|_|_|_|_|_|_|_|_|_|_|_|i := i
  all_goals first
    | omega
    | simp only [BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_fld,
        BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, Nat.testBit_two_pow_mul,
        BitVec.getLsbD_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff, decide_true,
        decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false,
        Nat.zero_add, Nat.add_zero, ge_iff_le, Nat.le_refl, Nat.lt_irrefl, Nat.reduceMul]
      try bv_decide

theorem immB_bv (w : BitVec 32) :
    BitVec.ofNat 13 (fld w.toNat 31 31 <<< 12 ||| fld w.toNat 7 7 <<< 11 |||
      fld w.toNat 30 25 <<< 5 ||| fld w.toNat 11 8 <<< 1) =
      w.extractLsb' 31 1 ++ w.extractLsb' 7 1 ++ w.extractLsb' 25 6 ++ w.extractLsb' 8 4 ++ 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain _|_|_|_|_|_|_|_|_|_|_|_|_|i := i
  all_goals first
    | omega
    | simp only [BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_fld,
        BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, Nat.testBit_two_pow_mul,
        BitVec.getLsbD_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff, decide_true,
        decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false,
        Nat.zero_add, Nat.add_zero, ge_iff_le, Nat.le_refl, Nat.lt_irrefl, Nat.reduceMul]
      try bv_decide

theorem immJ_bv (w : BitVec 32) :
    BitVec.ofNat 21 (fld w.toNat 31 31 <<< 20 ||| fld w.toNat 19 12 <<< 12 |||
      fld w.toNat 20 20 <<< 11 ||| fld w.toNat 30 21 <<< 1) =
      w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i := i
  all_goals first
    | omega
    | simp only [BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_fld,
        BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, Nat.testBit_two_pow_mul,
        BitVec.getLsbD_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff, decide_true,
        decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false,
        Nat.zero_add, Nat.add_zero, ge_iff_le, Nat.le_refl, Nat.lt_irrefl, Nat.reduceMul]
      try bv_decide

/-! ## Case split of the user decoder -/

/-- Split `h : decode32 w = some i` (or `decode16`) into one goal per decoded instruction shape,
with the field values that select it as hypotheses. -/
macro "user_cases " h:ident : tactic => `(tactic| (
  simp only [decode32, decode16] at $h:ident
  repeat' (first
    | (subst $h:ident)
    | (rcases $h:ident with ⟨_, $h:ident, ⟨⟩⟩)
    | (split at $h:ident)
    | (simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, decodeOp, decodeOp32,
        decodeLoad, decodeStore, decodeBranch, decodeAmo, decodeWidth, decodeFFmt, decodeOpFp,
        Option.some.injEq, reduceCtorEq] at $h:ident))))

/-- Turn the user decoder's field hypotheses `fld w.toNat hi lo = v` into known-bits facts. -/
macro "fld_facts" : tactic => `(tactic| (
  simp only [Bool.and_eq_true, beq_iff_eq, nat_or_eq_zero, Nat.shiftLeft_eq_zero_iff, fld_eq_iff,
    Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceLT, and_true, not_and, not_true,
    imp_false] at *))

/-- Rewrite the user instruction's immediates (built from `fld`s) into bit slices of the word. -/
macro "imm_norm" : tactic => `(tactic| (
  simp only [immS_bv, immB_bv, immJ_bv, ofNat_fld, Nat.reduceAdd, Nat.reduceSub]))

set_option hygiene false in
/-- `rd` of the word is zero (from the known-bits facts): rewrite it to `0`. -/
macro "rd_zero" : tactic => `(tactic| (
  have hrd : reg (fld w.toNat 11 7) = 0 := by
    rw [reg, ofNat_fld w 11 7 5 rfl]; bv_decide
  simp only [hrd]))

/-- Instructions that read or write floating-point state: the F/D instructions, and CSR accesses to
`fflags` (1), `frm` (2) and `fcsr` (3). Their refinement is the FP build's (`fp`) business. -/
def UsesFP : Instr → Bool
  | .csr _ _ _ _ c => c.toNat == 1 || c.toNat == 2 || c.toNat == 3
  | .fload .. | .fstore .. | .fma .. | .fbin .. | .fsqrt .. | .fsgnj .. | .fminmax .. | .fcmp ..
  | .fclass .. | .fcvtFF .. | .fcvtToInt .. | .fcvtOfInt .. | .fmvToInt .. | .fmvOfInt .. => true
  | _ => false

/-- A CSR access to any CSR other than `fflags`/`frm`/`fcsr` traps in the user model. -/
theorem csr_fails (op : CsrOp) (imm : Bool) (rd : Reg) (src : BitVec 5) (c : BitVec 12)
    (h : UsesFP (.csr op imm rd src c) = false) :
    ∀ s len, ∃ e, exec (.csr op imm rd src c) len s = .error e := by
  intro s len
  have hn : csrRead s c = none := by
    simp only [UsesFP, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    unfold csrRead; split <;> simp_all
  exact ⟨.illegal, by simp [exec, hn]; rfl⟩

set_option hygiene false in
/-- `rs2` of the word is zero (from the known-bits facts): rewrite it to `0`. -/
macro "rs2_zero" : tactic => `(tactic| (
  have hrs2 : reg (fld w.toNat 24 20) = 0 := by
    rw [reg, ofNat_fld w 24 20 5 rfl]; bv_decide
  simp only [hrs2]))

theorem bv_ofNat_or (k a b : Nat) : BitVec.ofNat k (a ||| b) = BitVec.ofNat k a ||| BitVec.ofNat k b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_ofNat, Nat.testBit_or, hi]

theorem bv_ofNat_shl (k a s : Nat) : BitVec.ofNat k (a <<< s) = BitVec.ofNat k a <<< s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases h : s ≤ i
  · simp [h, show i - s < k by omega, show ¬ i < s by omega]
  · simp [h, show i < s by omega]

theorem bv_ofNat_fld {n : Nat} (w : BitVec n) (k hi lo : Nat) :
    BitVec.ofNat k (fld w.toNat hi lo) = (w.extractLsb' lo (hi + 1 - lo)).setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_ofNat, testBit_fld, hi', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, decide_true, Bool.true_and]

theorem bv_ofNat_add (k a b : Nat) : BitVec.ofNat k (a + b) = BitVec.ofNat k a + BitVec.ofNat k b := by
  simp [BitVec.ofNat_add]

/-- Push `BitVec.ofNat` of a field expression into bit-vector operations on the word. -/
macro "bv_norm" : tactic => `(tactic| (
  simp only [reg, sext, bv_ofNat_or, bv_ofNat_shl, bv_ofNat_fld, bv_ofNat_add, Nat.reduceAdd,
    Nat.reduceSub]))


/-- Split `some x = some y` for constructed Sail instructions into per-field equations and close
each by bit-blasting. Used for compressed instructions after `sail_expand`. -/
macro "c_fields" : tactic => `(tactic| (
  simp only [toSail, toSailMem, opToSail, opImmToSail, shiftImmToSail, shiftImmWToSail, brToSail,
    rr, Option.some.injEq, Prod.mk.injEq, regidx.Regidx.injEq,
    instruction.LOAD.injEq, instruction.STORE.injEq, instruction.ITYPE.injEq,
    instruction.RTYPE.injEq, instruction.RTYPEW.injEq, instruction.ADDIW.injEq,
    instruction.SHIFTIOP.injEq, instruction.UTYPE.injEq, instruction.JAL.injEq,
    instruction.JALR.injEq, instruction.BTYPE.injEq,
    creg2reg_idx, encdec_creg_backwards, ldUnsigned, ldWidth, stWidth, and_true, true_and]
  all_goals and_intros
  all_goals first
    | rfl
    | ((try bv_norm); (try sail_bv_simp); bv_decide)))

theorem c_ntl_nop (op : ntl_type) : NopStep (.C_NTL op) := fun _ _ => rfl

set_option hygiene false in
open Lean Elab Tactic in
/-- Prove `Matches fp i ins` for the user instruction `i` of a word and Sail's decoding `ins`,
choosing the one applicable proof from the heads of `i` and `ins` (failed `rfl` attempts on symbolic
words are expensive, so none are tried speculatively). -/
elab "sym_match" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Matches 3 do throwError "sym_match: not a Matches goal"
  let i := t.getArg! 1
  let ins := (← whnfR (t.getArg! 2))
  let some iH := i.getAppFn.constName? | throwError "sym_match: user instruction not concrete"
  let some sH := ins.getAppFn.constName? | throwError "sym_match: Sail instruction not concrete"
  let iH := iH.componentsRev.head!.toString
  let sH := sH.componentsRev.head!.toString
  let compressed := sH.startsWith "C_"
  let tacs : Array (TSyntax `tactic) ← match sH, iH with
    | "ILLEGAL", _ => throwError "sym_match: Sail decodes the word as ILLEGAL{indentExpr i}"
    | "NTL", _ => pure #[← `(tactic| refine Matches.base (MatchesBase.nop ?_ (ntl_nop _))),
        ← `(tactic| rd_zero), ← `(tactic| exact exec_op_x0 _ _ _)]
    | "C_NTL", _ => pure #[← `(tactic| refine Matches.base (MatchesBase.nop ?_ (c_ntl_nop _))),
        ← `(tactic| rd_zero), ← `(tactic| exact exec_op_x0 _ _ _)]
    | "C_NOP", _ => pure #[← `(tactic| refine Matches.base (MatchesBase.nop ?_ (c_nop_nop _))),
        ← `(tactic| rd_zero), ← `(tactic| exact exec_opImm_x0 _ _ _)]
    | "ZICBOP", _ => pure #[← `(tactic| refine Matches.base (MatchesBase.prefetch ?_)),
        ← `(tactic| rd_zero), ← `(tactic| exact exec_opImm_x0 _ _ _)]
    | "ZBB_EXTOP", "op" => pure #[← `(tactic| rs2_zero),
        ← `(tactic| refine Matches.base (MatchesBase.reg (zexth_regStep _ _) ?_)),
        ← `(tactic| exact fun _ _ => rfl)]
    | _, "fence" | _, "fencei" | _, "ecall" | _, "ebreak" => pure #[← `(tactic| sail_match)]
    | _, "load" | _, "store" =>
      if compressed then
        pure #[← `(tactic| sail_expand), ← `(tactic| refine MatchesBase.mem ?_), ← `(tactic| c_fields)]
      else pure #[← `(tactic| try imm_norm), ← `(tactic| exact Matches.base (MatchesBase.mem rfl))]
    | _, "lui" | _, "auipc" | _, "jal" | _, "jalr" | _, "branch" | _, "opImm" | _, "shiftImm"
    | _, "shiftImmW" | _, "op" | _, "unary" =>
      if compressed then
        pure #[← `(tactic| sail_expand), ← `(tactic| refine MatchesBase.core ?_), ← `(tactic| c_fields)]
      else pure #[← `(tactic| try imm_norm), ← `(tactic| exact Matches.base (MatchesBase.core rfl))]
    | _, "lr" | _, "sc" | _, "amo" => pure #[← `(tactic| exact Matches.base (MatchesBase.amo _ _ rfl))]
    | _, "csr" => pure #[← `(tactic| exact Matches.base (MatchesBase.fails (csr_fails _ _ _ _ _ hfp)))]
    | _, _ => throwError "sym_match: no rule for {iH} / {sH}"
  for tac in tacs do evalTactic tac

/-! ## Decoding agreement for every 32-bit word -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Decoder agreement, all 32-bit words.** Whenever the user decoder accepts a word `w` as an
instruction `i` that does not touch floating-point state, Sail's decoder — in every state satisfying
`DecEnv` — decodes `w` without changing the state to an instruction that `i` refines. -/
theorem decode32_sail (w : BitVec 32) (i : Instr) (h : decode32 w = some i)
    (hfp : UsesFP i = false) (σ : SState) (hσ : DecEnv σ) :
    ∃ ins, ext_decode w σ = .ok ins σ ∧ Matches (fun _ => none) i ins := by
  user_cases h
  all_goals first | (simp only [UsesFP, Bool.true_eq_false] at hfp; done) | skip
  all_goals fld_facts
  all_goals sym_decode_all w, hσ
  all_goals sym_match

/-! ## Decoding agreement for every 16-bit (compressed) word -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Decoder agreement, all 16-bit words.** Whenever the user decoder accepts a halfword `w` as a
compressed instruction `i` that does not touch floating-point state, Sail's compressed decoder (in
any `DecEnv` state) accepts it too, and the result `Matches` `i` — mostly by one `ExecuteAs`
expansion to the base instruction that `toSail`/`toSailMem` assigns to `i`. -/
theorem decode16_sail (w : BitVec 16) (i : Instr) (h : decode16 w = some i)
    (hfp : UsesFP i = false) (σ : SState) (hσ : DecEnv σ) :
    ∃ ins, ext_decode_compressed w σ = .ok ins σ ∧ Matches (fun _ => none) i ins := by
  user_cases h
  all_goals first | (simp only [UsesFP, Bool.true_eq_false] at hfp; done) | skip
  all_goals fld_facts
  all_goals sym_decode_all w, hσ
  all_goals sym_match

end RV64.User.SailRefine.DecodeAll
