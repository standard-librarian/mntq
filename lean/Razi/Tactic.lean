module

public meta import Lean
import Aesop
import Mathlib.Tactic.Tauto
import Razi.Core

/-!
# `Razi.Tactic` — Multi-Round Skolemization & Relational Forward-Chaining Tactic (`razi_saturate`)

Automatically discharges multi-step Skolem existential chains and relational
*Qiyas al-Musawah* (transitivity/symmetry/functionality) proofs across arbitrary
Kripke frames (`K`, `T`, `K4`, `S4`, `S5`) without manual intermediate lemmas.
-/

public section

namespace Razi.Tactic

open Lean Meta Elab Tactic

/-- Decompose all local `∃ x, P x` and `A ∧ B` hypotheses in the current goal,
    exposing fresh Skolem witnesses (`F.Entity` / `F.World`) and atomic facts. -/
meta def unpackHypotheses : TacticM Bool := do
  let mut changed := false
  let worklist ← withMainContext do
    let lctx ← getLCtx
    let mut arr : Array FVarId := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        arr := arr.push decl.fvarId
    return arr
  for fvar in worklist do
    let shouldUnpack ← withMainContext do
      let lctxNow ← getLCtx
      let some decl := lctxNow.find? fvar | return false
      let ty ← whnf decl.type
      return ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2
    if shouldUnpack then
      let mvarId ← getMainGoal
      let name1 ← mkFreshUserName `s
      let name2 ← mkFreshUserName `hs
      try
        let res ← mvarId.cases fvar #[{ varNames := [name1, name2] }]
        if let #[sg] := res then
          replaceMainGoal [sg.mvarId]
          changed := true
      catch _ =>
        pure ()
  return changed

/-- Collect all local ground terms whose type is definitionally equal to `targetType`. -/
meta def collectTermsOfType (targetType : Expr) : TacticM (Array Expr) :=
  withMainContext do
    let mut out : Array Expr := #[]
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail then
        if ← isDefEq decl.type targetType then
          out := out.push decl.toExpr
    return out

/-- Try to synthesize a proof of a ground antecedent `ant` (supports atomic facts and conjunctions `A ∧ B`)
    from existing local hypotheses. -/
meta partial def findGroundProof (ant : Expr) (facts : Array (Expr × Expr)) : MetaM (Option Expr) := do
  let antW ← whnf ant
  if antW.isAppOfArity ``And 2 then
    let a := antW.getArg! 0
    let b := antW.getArg! 1
    if let some pa ← findGroundProof a facts then
      if let some pb ← findGroundProof b facts then
        return some (← mkAppM ``And.intro #[pa, pb])
    return none
  for (fExpr, fTy) in facts do
    if ← isDefEq fTy ant then
      return some fExpr
  return none

/-- Single round of forward-chaining instantiation:
    - Unpacks `∃` and `∧` hypotheses (adding fresh Skolem witnesses to context).
    - Fires `∀ (w : World), ...`, `∀ (w : World) (x : Entity), P → Q`,
      and `∀ (w : World) (x y z : Entity), R x y ∧ R y z → R x z` (transitivity / *Qiyas al-Musawah*)
      whenever antecedents are already present as ground facts! -/
meta def saturateOnce : TacticM Bool := do
  let mut changed := false
  while ← unpackHypotheses do
    changed := true

  let newHyps ← withMainContext do
    let lctx ← getLCtx
    -- Collect existing ground facts `(expr, type)` and domain terms by type
    let mut facts : Array (Expr × Expr) := #[]
    let mut seenTypes : Array Expr := #[]
    let mut rules : Array (Expr × Expr) := #[]

    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ← isProp ty then
        if ty.isForall then
          rules := rules.push (decl.toExpr, ty)
        else
          facts := facts.push (decl.toExpr, ty)
          seenTypes := seenTypes.push ty

    let mut newHyps : Array (Expr × Expr) := #[]

    let alreadyKnown := fun (ty : Expr) (seen : Array Expr) (pending : Array (Expr × Expr)) => do
      for s in seen do
        if ← isDefEq s ty then return true
      for (_, pt) in pending do
        if ← isDefEq pt ty then return true
      return false

    for (rExpr, rTy) in rules do
      -- Extract leading non-Prop domain binders (World / Entity)
      let (mvars, binderInfos, _body) ← forallMetaTelescopeReducing rTy
      let _ := binderInfos
      let mut nonPropMvars : Array Expr := #[]
      for mv in mvars do
        let mvTy ← inferType mv
        if !(← isProp mvTy) then
          nonPropMvars := nonPropMvars.push mv

      -- Skip rules with more than 4 domain binders (prevents combinatorial blowup)
      if nonPropMvars.size == 0 || nonPropMvars.size > 4 then
        continue

      -- Gather candidate ground terms for each non-Prop binder
      let mut domains : Array (Array Expr) := #[]
      let mut emptyDom := false
      for mv in nonPropMvars do
        let mvTy ← inferType mv
        let cands ← collectTermsOfType mvTy
        if cands.isEmpty then
          emptyDom := true
          break
        domains := domains.push cands
      if emptyDom then continue

      -- Cap Cartesian product size to keep tactic fast & deterministic
      let mut totalProd := 1
      for d in domains do
        totalProd := totalProd * d.size
      if totalProd > 256 then continue

      -- Enumerate ground tuples and fire matching implications
      let mut tuples : Array (Array Expr) := #[#[]]
      for d in domains do
        let mut next : Array (Array Expr) := #[]
        for t in tuples do
          for elem in d do
            next := next.push (t.push elem)
        tuples := next

      for tup in tuples do
        let mut curExpr := rExpr
        let mut curTy := rTy
        let mut ok := true
        for arg in tup do
          let curTyW ← whnf curTy
          if curTyW.isForall then
            let domTy := curTyW.bindingDomain!
            let argTy ← inferType arg
            if ← isDefEq domTy argTy then
              curExpr := mkApp curExpr arg
              curTy := curTyW.bindingBody!.instantiate1 arg
            else
              ok := false
              break
          else
            ok := false
            break
        if !ok then continue

        -- Discharge any leading Prop antecedents via existing ground facts
        let mut discharged := true
        let mut stepLimit := 4
        while stepLimit > 0 do
          stepLimit := stepLimit - 1
          let curTyW ← whnf curTy
          if curTyW.isArrow then
            let dom := curTyW.bindingDomain!
            if ← isProp dom then
              if let some pf ← findGroundProof dom facts then
                curExpr := mkApp curExpr pf
                curTy := curTyW.bindingBody!
                continue
              else
                discharged := false
                break
          break
        if !discharged then continue

        let resTy ← instantiateMVars curTy
        if resTy.isForall then continue
        if ← alreadyKnown resTy seenTypes newHyps then continue
        newHyps := newHyps.push (curExpr, resTy)
        if newHyps.size >= 40 then break
    return newHyps

  if !newHyps.isEmpty then
    let mut mvarId ← getMainGoal
    for (pf, ty) in newHyps do
      let name ← mkFreshUserName `sat
      let (_, mvarId') ← (← mvarId.assert name ty pf).intro1P
      mvarId := mvarId'
    replaceMainGoal [mvarId]
    changed := true
    while ← unpackHypotheses do
      pure ()

  return changed

/-- Close an existential goal `∃ x, P x` by trying each ground term of the binder's type
    with `findGroundProof`! -/
elab "razi_close_exists" : tactic => withMainContext do
  let mvarId ← getMainGoal
  let target ← whnf (← mvarId.getType)
  if !target.isAppOfArity ``Exists 2 then
    throwError "razi_close_exists: goal is not existential"
  let domTy := target.getArg! 0
  let pred := target.getArg! 1
  let cands ← collectTermsOfType domTy
  let lctx ← getLCtx
  let mut facts : Array (Expr × Expr) := #[]
  for decl in lctx do
    if !decl.isImplementationDetail then
      let ty ← instantiateMVars decl.type
      if ← isProp ty then
        if !ty.isForall then
          facts := facts.push (decl.toExpr, ty)
  for c in cands do
    let instTy ← whnf (mkApp pred c)
    if let some pf ← findGroundProof instTy facts then
      let witness ← mkAppOptM ``Exists.intro #[some domTy, some pred, some c, some pf]
      mvarId.assign witness
      replaceMainGoal []
      return
  throwError "razi_close_exists: no matching ground witness found"

/-- Multi-round Skolemization + relational forward-chaining tactic (up to 5 rounds). -/
elab "razi_saturate" : tactic => do
  for _ in [0:5] do
    let progressed ← saturateOnce
    if !progressed then break

end Razi.Tactic

end
