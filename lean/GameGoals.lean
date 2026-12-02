-- `game_goals`: the goals as JSON, for the board — each hypothesis and the
-- target as text, with a table of its pieces: where each is in the text
-- ([s, e), in characters), its type, and the `conv` steps that reach it
-- (enter [1, k, 2]; and how many `fun`s after). The board lights and hovers
-- by the table, and a swap of one piece goes straight to it with conv:
-- `conv => enter [1, k, 2]; rw [two_mul]` changes that 2 * k and no other.
-- Played after the level's tactics; logged as one info message.
-- (Mathlib games only: the steps come from Mathlib's conv widget.)
-- (Without Mathlib — our own levels, run on plain Lean — the server swaps
-- the part between the CONV markers for a stub: the table, but no paths.)
section
open Lean Meta Elab Tactic

namespace GameGoals

-- CONV BEGIN
open Mathlib.Tactic.Conv in
/-- The `enter` arguments and the count of trailing `fun`s for a conv path. -/
private partial def steps : Path → Option (List String × Nat)
  | .arg n all next => (fun (r, f) => (((if all then "@" else "") ++ toString n) :: r, f)) <$> steps next
  | .type next => (fun (r, f) => ("1" :: r, f)) <$> steps next
  | .body n next =>
    let s := toString n.eraseMacroScopes
    -- (a name that can be typed back, else _)
    let s := if s.all (fun c => c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127) && !s.isEmpty then s else "_"
    (fun (r, f) => (s :: r, f)) <$> steps next
  | .fun d => some ([], d)

open Mathlib.Tactic.Conv in
/-- The conv steps to a piece (none if conv can't go there). -/
private def pathTo (root : Expr) (pos : SubExpr.Pos) : MetaM (Option (List String × Nat)) := do
  try
    return steps (← Path.ofSubExprPos root pos)
  catch _ => return none
-- CONV END

/-- The type of a piece, printed (none if it can't be worked out). -/
private def typeOf (ti : TermInfo) : MetaM (Option String) := do
  try
    withLCtx ti.lctx {} do
      return some (toString (← ppExpr (← inferType ti.expr)))
  catch _ => return none

/-- Walk the printed text: its characters, and each piece's range, type and path. -/
private partial def walk (root : Expr) (infos : SubExpr.PosMap Elab.Info) :
    Widget.TaggedText (Nat × Nat) → StateT (String × Array Json) MetaM Unit
  | .text s => modify fun (b, a) => (b ++ s, a)
  | .append xs => do for x in xs do walk root infos x
  | .tag (n, _) c => do
    let start := (← get).1.length
    walk root infos c
    let stop := (← get).1.length
    let some (.ofTermInfo ti) := infos.get? n | return
    let ty ← typeOf ti
    let path ← pathTo root n
    let j := Json.mkObj ([("s", toJson start), ("e", toJson stop)]
      ++ (match ty with | some t => [("type", toJson t)] | none => [])
      ++ (match path with
          | some (p, f) => [("path", toJson p)] ++ (if f > 0 then [("funs", toJson f)] else [])
          | none => []))
    modify fun (b, a) => (b, a.push j)

/-- One expression, printed on one line, with its pieces. -/
private def table (e : Expr) : MetaM Json := do
  let e ← instantiateMVars e
  let ⟨fmt, infos⟩ ← PrettyPrinter.ppExprWithInfos e
  let tt := Widget.TaggedText.prettyTagged fmt (w := 100000)
  let ((), (text, pieces)) ← (walk e infos tt).run ("", #[])
  return Json.mkObj [("text", toJson text), ("pieces", Json.arr pieces)]

elab "game_goals" : tactic => do
  let goals ← getGoals
  let mut out := #[]
  for g in goals do
    if ← g.isAssigned then continue
    let j ← g.withContext do
      let mut hyps := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        hyps := hyps.push (Json.mkObj [("name", toJson (toString d.userName)), ("type", ← table d.type)])
      pure (Json.mkObj [("case", toJson (toString (← g.getTag))), ("hyps", Json.arr hyps), ("target", ← table (← g.getType))])
    out := out.push j
  logInfo m!"GAME_GOALS {(Json.arr out).compress}"

end GameGoals

end
