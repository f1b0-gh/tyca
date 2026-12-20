import Reports

namespace Diagnostics
open Document Analysis Named Bindings Reports

def ratio (v : Value) (n : Int) (d : Nat) : Option Unit := do
  if d == 0 then return ← guard (nullValue v)
  keys v ["numerator","denominator"]
  let a ← (← v.get "numerator").number
  let b ← nat v "denominator"
  guard (0 < b ∧ Nat.gcd a.natAbs b = 1 ∧ a * d = n * b)

abbrev Pair := Nat × Nat

def difference (a b : Pair) : Int × Nat :=
  (Int.ofNat (a.1*b.2) - Int.ofNat (b.1*a.2),a.2*b.2)

def crossing (a b : Option Bool) : Option Bool := do return (← a) != (← b)

def influence (id : String) (before after : Pair) (v : Value) : Option Unit := do
  keys v ["case","counts","change","influential"]
  guard ((← text v "case") == id && (← count (← v.get "counts")) == after)
  let (n,d) := difference after before
  ratio (← v.get "change") n d
  guard ((← flag v "influential") == if d == 0 then none else some (decide (10*n.natAbs > d)))

def predict (cols : List String) (except : String) (xs : List Nat) :
    Nat → Value → Option (Option Bool)
  | 0, _ => none
  | fuel+1, p => do
    let kind ← text p "kind"
    match kind with
    | "is" =>
      keys p ["kind","column","value"]
      let c ← text p "column"
      guard (c != except)
      let x ← xs[cols.idxOf c]?
      let b ← bit p "value"
      return if x < 2 then some (x == b.toNat) else none
    | "not" =>
      keys p ["kind","predicate"]
      return (← predict cols except xs fuel (← p.get "predicate")).map (!·)
    | "all" | "any" =>
      keys p ["kind","of"]
      let ps ← (← array p "of").mapM (predict cols except xs fuel)
      guard (!ps.isEmpty)
      let a := kind == "all"
      return if ps.contains (some (!a)) then some (!a) else if ps.contains none then none else some a
    | _ => none

/-- Eliminate derived columns in dependency order. A cycle leaves nodes behind. -/
def independent (cols : List String) (except : String) (graph : Value) : Option Unit := do
  let edges ← (← graph.fields).mapM fun (name,v) => do
    let ds ← strings v
    guard (cols.contains name && name != except && !ds.isEmpty &&
      ds.all (fun c => cols.contains c && c != except))
    return (name,ds)
  let mut remaining := edges
  for _ in edges do
    let names := remaining.map Prod.fst
    remaining := remaining.filter fun (_,ds) => ds.any names.contains
  guard remaining.isEmpty

def audit (s : Study) (t : Rule) (q v : Value) : Option Unit := do
  keys v ["score","declared_only","predicted_only","unevaluable","agreement","small_sample",
    "leave_one_out","counterfactual","co_missing","c1","c2","c3"]
  Reports.score s t (← v.get "score")
  let study ← (← q.get "problem").get "study"
  let cols ← (← array study "conditions").mapM (text · "name")
  let cases ← array study "cases"
  let decl ← q.get "declaration"
  let c ← text decl "column"
  guard (s.field.contains c)
  let j := s.field.idxOf c
  independent cols c ((decl.get "derived").getD (.obj []))
  let p := (decl.get "predicate").getD .null
  let back := (decl.get "add_back").getD (.obj [])
  let fs ← array v "counterfactual"
  guard ((← back.fields).length == fs.length)
  let before := counts s.rows t
  let mut num := 0
  let mut declared := []
  let mut predicted := []
  let mut unsure := []
  for r in s.rows do
    let id ← s.ids[r.id]?
    let x ← r.x[j]?
    if !nullValue p then
      let xs ← (← array (← cases[r.id]?) "values").mapM code
      match ← predict cols c xs 128 p with
      | none => unsure := id :: unsure
      | some true => if x == 3 then predicted := id :: predicted
      | some false => if x != 3 then declared := id :: declared
    if let some a := back.get id then
      let r' := {r with x := r.x.set j (← bool a).toNat}
      guard (x == 3 && observed r')
      influence id before (counts (r' :: s.rows) t) (← fs[num]?)
      num := num + 1
  guard (num == fs.length)
  guard ((← texts v "declared_only") == declared.reverse && (← texts v "predicted_only") == predicted.reverse)
  guard ((← texts v "unevaluable") == unsure.reverse)
  let agree := if nullValue p then none else if !declared.isEmpty || !predicted.isEmpty then some false
               else if unsure.isEmpty then some true else none
  guard ((← flag v "agreement") == agree)
  let rs := scored s.rows
  guard ((← bit v "small_sample") == decide (rs.length < 5))
  guard ((← texts v "c1") == (← rowIds s rs))
  guard ((← texts v "c2") == (← rowIds s (s.rows.filter fun r => eligible r && r.x.contains 2)))
  guard ((← texts v "c3") == (← rowIds s (s.rows.filter fun r => eligible r && !r.x.contains 2 && r.y == 2)))
  let ix := List.range (s.field.length+1)
  let missing := fun (r : Row) (i : Nat) => (r.x ++ [r.y])[i]? == some 2
  let matrix ← (← array v "co_missing").mapM fun a => do (← a.list).mapM Value.natural
  guard (matrix == ix.map (fun i => ix.map fun h =>
    (s.rows.filter fun r => missing r i && missing r h).length))
  let loo ← array v "leave_one_out"
  guard (loo.length == rs.length)
  for (r,f) in rs.zip loo do
    influence (← s.ids[r.id]?) before (counts (rs.filter (·.id != r.id)) t) f
end Diagnostics
