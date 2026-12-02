-- How ∃ is shown: with its variables' types, grouped — ∃ a : A, a = a,
-- ∃ x y : ℝ, …, ∃ (n : ℕ) (b : Bool), … — where Lean would print ∃ a, a = a.
-- (fun stays as it was; ∃ x > 0 and ∃ x ∈ s are left to Mathlib's short
-- forms.) Elaborated after the imports, before each game's own Lean; needs
-- `import Lean` (or anything that imports it, like Mathlib).
section
open Lean PrettyPrinter Delaborator
open Lean.PrettyPrinter.Delaborator.SubExpr



namespace GameQuantifiers

private abbrev Binder := TSyntax ``Lean.binderIdent
private abbrev BracketedBinder := TSyntax ``Lean.bracketedExplicitBinders

private structure BinderGroup where
  domain : Expr
  typeStx : Term
  names : Array Binder := #[]
  deriving Inhabited

private def isExistsLambda (e : Expr) : Bool :=
  e.isAppOfArity ``Exists 2 && e.appArg!.isLambda

private partial def collect (groups : Array BinderGroup) (used : NameSet) :
    DelabM (Array BinderGroup × Term) := do
  let e ← getExpr
  if !isExistsLambda e then
    return (groups, ← delab)
  withAppArg do
    let domain := (← getExpr).bindingDomain!
    let merge := groups.back?.any (fun g => g.domain == domain)
    let group : BinderGroup ← if merge then
      pure groups.back!
    else
      pure { domain := domain, typeStx := ← withBindingDomain delab }
    let pre := if merge then groups.pop else groups
    withBindingBodyUnusedName (avoid := used) fun stx => do
      let id : Ident := ⟨stx⟩
      let binder ← `(binderIdent| $id:ident)
      let group := { group with names := group.names.push binder }
      collect (pre.push group) (used.insert id.getId)

private def bracket (g : BinderGroup) : DelabM BracketedBinder := do
  let names := g.names
  let ty := g.typeStx
  `(bracketedExplicitBinders| ($names:binderIdent* : $ty))

/-- `∃ x, x > 0 ∧ p`, `∃ x, x ∈ s ∧ p` …: left to Mathlib, which prints
`∃ x > 0, p` and `∃ x ∈ s, p` (the type is plain from the bound). -/
private def isBinderPred (e : Expr) : Bool := Id.run do
  let body := e.appArg!.bindingBody!
  unless body.isAppOfArity ``And 2 do return false
  let lhs := body.appFn!.appArg!
  let rels := [``GT.gt, ``LT.lt, ``GE.ge, ``LE.le, ``Membership.mem, ``Ne,
    ``HasSubset.Subset, ``HasSSubset.SSubset, ``Superset, ``SSuperset]
  let isNotMem := lhs.isAppOfArity ``Not 1 && lhs.appArg!.getAppFn.isConstOf ``Membership.mem
  return (rels.any lhs.getAppFn.isConstOf || isNotMem)

@[delab app.Exists]
def delabTypedExists : Delab := do
  guard (← getPPOption getPPNotation)
  guard (!(← getPPOption getPPExplicit))
  guard (isExistsLambda (← getExpr))
  guard (!isBinderPred (← getExpr))
  let (groups, body) ← collect #[] {}
  if groups.size == 1 then
    let g := groups[0]!
    let names := g.names
    let ty := g.typeStx
    `(∃ $names:binderIdent* : $ty, $body)
  else
    let bs ← groups.mapM bracket
    let first := bs[0]!
    let rest := bs.extract 1 bs.size
    `(∃ $first:bracketedExplicitBinders $rest:bracketedExplicitBinders*, $body)

end GameQuantifiers

end
