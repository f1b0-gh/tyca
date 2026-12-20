import Diagnostics

namespace Calibrated
open Document Analysis Named Bindings Reports Diagnostics

abbrev Samples := List (List Nat × Nat × Nat)

def weighted (rows : Samples) (t : Rule) (p q k : Nat) (w : Bool) (v : Value) :
    Option (Pair × Option Bool) := do
  keys v ["support","consistency","coverage","passes"]
  let (n,d,y,s) := fuzzyTotals rows t w
  let pass := if s < k then none else some (decide (p*d ≤ q*n))
  guard ((← nat v "support") == s && (← flag v "passes") == pass)
  ratio (← v.get "consistency") n d
  ratio (← v.get "coverage") n y
  return ((n,d),pass)

def compareMass (rs : Samples) (t : Rule) (p q k : Nat) (v : Value) : Option Unit := do
  keys v ["standard","weighted","delta","crossing"]
  let (a,x) ← weighted rs t p q k false (← v.get "standard")
  let (b,y) ← weighted rs t p q k true (← v.get "weighted")
  let (n,d) := difference a b
  ratio (← v.get "delta") n d
  guard ((← flag v "crossing") == crossing x y)

def search (request : Value) (sizes : List Nat) (m : Nat) (ts : Rule) (test : Term → Bool) :
    Option Unit := do
  guard (sizes.length ≤ 12)
  guard ((ts.zip ts.tail).all fun (x,y) => Work.earlier true x y)
  guard (sameTerms ts (minimal (multiWords sizes) test))
  Work.equalities request sizes m ts

def insertSorted (x : List Nat) : List (List Nat) → List (List Nat)
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y :: insertSorted x ys

def fuzzy (r : Record) : Option Unit := do
  let v := r.result
  let problem ← r.request.get "problem"
  let (p,q,k) ← policy problem
  let cases ← array problem "cases"
  let names ← (← array problem "conditions").mapM (text · "name")
  let ids ← cases.mapM (text · "id")
  let n := names.length
  let rs ← cases.mapM fun c => do
    let xs ← (← array c "values").mapM degree
    guard (xs.length == n)
    return (xs, ← degree (← c.get "outcome"), ← degree (← c.get "weight"))
  if r.op == "fuzzy_search" then
    let items ← v.list
    let ts ← items.mapM fun item => do
      keys item ["term","score"]
      let t ← single (← item.get "term")
      compareMass rs [t] p q k (← item.get "score")
      return t
    return ← search r.request (List.replicate n 2) rs.length ts (fuzzyPass rs p q k)
  keys v ["score","order","excluded"]
  let t ← rule (← r.request.get "rule")
  guard (t.all fun a => a.length == n)
  compareMass rs t p q k (← v.get "score")
  guard ((← texts v "excluded") == (((rs.zip ids).filter fun (x,_) => x.2.2 == 0).map Prod.snd))
  let order ← array v "order"
  guard (order.length == n)
  for (col,i) in names.zipIdx do
    let a ← order[i]?
    keys a ["condition","comparable","inversion"]
    guard ((← text a "condition") == col)
    let values : List (List Nat) ← rs.zipIdx.mapM fun ((xs,_,w),j) => do return [← xs[i]?,w,j]
    let sorted := values.foldr insertSorted []
    let adj := sorted.zip sorted.tail
    guard ((← bit a "comparable") == adj.any (fun (x,y) => x[0]? != y[0]?))
    let pair := adj.find? fun (x,y) => decide (x[1]?.getD 0 > y[1]?.getD 0)
    let actual ← nullable strings (← a.get "inversion")
    if let some (x,y) := pair then
      guard (actual == some [← ids[← x[2]?]?, ← ids[← y[2]?]?])
    else guard actual.isNone

end Calibrated
