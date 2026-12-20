import Bindings

/-! Independent cost of successful exhaustive searches. Costs are natural
    numbers. A rejected or exhausted run has no certified answer. -/
namespace Work
open Analysis Named Document

def charge (fuel cost : Nat) := if cost ≤ fuel then some (fuel - cost) else none

def pay (fuel : Nat) : List Nat → Option Nat
  | [] => some fuel
  | x :: xs => (charge fuel x).bind (fun left => pay left xs)

theorem exact_budget (fuel : Nat) (xs : List Nat) : pay fuel xs = charge fuel xs.sum := by
  induction xs generalizing fuel with
  | nil => simp [pay,charge]
  | cons x xs ih =>
    rw [pay,List.sum_cons]
    by_cases h : x ≤ fuel
    · simp [charge,h,ih]
      split <;> split <;> first | rfl | omega | congr 1 <;> omega
    · simp [charge,h,show ¬ x + xs.sum ≤ fuel by omega]

/-- Number of increasing selections of size k from n primes. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

theorem choose_exact (ts : Rule) (k : Nat) :
    ((subsets ts).filter (fun x => x.length == k)).length = choose ts.length k := by
  induction ts generalizing k with
  | nil => cases k <;> simp [subsets,choose]
  | cons t ts ih =>
    cases k with
    | zero => simp [subsets,List.filter_map,Function.comp_def,ih,choose]
    | succ k => simp [subsets,List.filter_map,Function.comp_def,ih,choose]

def coverCost (n positives terms : Nat) :=
  ((List.range terms).map fun i => choose n (i+1) * ((i+1) * positives)).sum

def weight (t : Term) := (t.filter (· != 0)).length
def mask (t : Term) (little : Bool) :=
  (if little then t.reverse else t).foldl (fun w v => 2*w + (v != 0).toNat) 0

/-- Binary search visits equal masks in descending assignment order.
    Equality and fuzzy searches enumerate level tuples in ascending order. -/
def earlier (little : Bool) (x y : Term) : Bool :=
  if weight x != weight y then decide (weight x < weight y)
  else if mask x little != mask y little then decide (mask x little < mask y little)
  else if little then decide (x < y) else decide (y < x)

def visitCosts (allTerms primes : Rule) (little : Bool) (comparison evaluation : Nat) :=
  allTerms.map fun t =>
    let previous := primes.filter (earlier little · t)
    1 + comparison * previous.length +
      if previous.any (proper · t) then 0 else evaluation

def allowed (q : Value) (cost : Nat) : Option Unit := do
  let fuel ← nat q "budget"
  guard (cost ≤ fuel ∧ fuel < 2^64)

def binary (r : Record) (s : Study) : Option Unit := do
  let n := s.field.length
  guard (n ≤ 12 && (!s.whole || s.rows.all eligible))
  let ps := candidates s r.op
  let size := 2^n
  let m := (s.rows.filter eligible).length
  let prep := size + m + (visitCosts (words [0,1,2] n) ps false 1 size).sum
  if r.op == "search" then return ← allowed r.request prep
  let sparse := r.op == "cover"
  let base := prep + if sparse then m * ps.length else 0
  if sparse && text r.result "status" == some "impossible" then
    return ← allowed r.request base
  let answer ← rule (← r.result.get "cover")
  let positives := if sparse then ((table s.rows n).filter (fun c => c.1 > 0)).length
                   else ((labels s.rows n s.p s.q s.k).filter id).length
  allowed r.request (base + coverCost ps.length positives answer.length + answer.length * m)

def equalities (q : Value) (sizes : List Nat) (m : Nat) (ps : Rule) : Option Unit := do
  guard (0 < sizes.length ∧ sizes.length ≤ 12)
  let n := sizes.length
  allowed q (visitCosts (multiWords sizes) ps true n (n*m)).sum

#print axioms exact_budget
#print axioms choose_exact
end Work

namespace Work
open Analysis Named Document

def mentioned (t : Rule) (i : Nat) := t.any (fun word => word[i]?.getD 0 != 0)

/-- Only unknowns mentioned by the disjunction are searched. Descending
    binary order ends at the first differing truth value, inclusive. -/
def rowCost (t : Rule) (r : Row) : Nat :=
  if t.length == 1 then 1 else
  let xs := r.x.zipIdx.map fun (x,i) => if x == 2 && !mentioned t i then 0 else x
  let values := (fillBits xs).reverse.map fun ys => t.any (accepts · ys)
  let length := (values.takeWhile fun x => some x == values.head?).length
  min (length+1) values.length * max 1 t.length

def infer (s : Study) (t : Rule) : Nat :=
  if s.whole && !s.rows.all eligible then 0 else
    ((s.rows.filter eligible).map (rowCost t)).sum

/-- Count a branch lookup even on a memo hit. Charge for the field and the
    inference once per different partial assignment. The recursion visits
    relevant cells in the producer's declared priority order. -/
abbrev Seen := List (List Row)

def designCost (t : Rule) : Nat → Study → Seen → Nat × Seen
  | 0, _, seen => (1,seen)
  | fuel+1, s, seen => Id.run do
    if seen.contains s.rows then return (1,seen)
    let mut memo := s.rows :: seen
    let mut total := 1 + s.rows.length + infer s t
    let ev := finding t s.p s.q s.k s.whole
    if !resolved (ev s.rows) then
      let cells := (s.rows.filter eligible).flatMap fun r =>
        let ix := (((List.range r.x.length).reverse).filter (mentioned t)) ++ [r.x.length]
        (ix.filter fun i => (r.x ++ [r.y])[i]? == some 2).map (fun i => (r.id,i))
      for c in cells do
        let no := answer s.rows c 0
        let yes := answer s.rows c 1
        let (a,ma) := designCost t fuel {s with rows := no} memo
        let (b,mb) := designCost t fuel {s with rows := yes} ma
        memo := mb
        total := total+a+b
        if resolved (ev no) && resolved (ev yes) then break
    return (total,memo)

def plan (q : Value) (s : Study) (t : Rule) : Option Unit := do
  let cost := infer s t
  let ev := finding t s.p s.q s.k s.whole s.rows
  let (lo,hi) := supportRange ((s.rows.filter eligible).map (alternatives · t))
  if resolved ev || (ev == 5 && lo == hi) then return ← allowed q cost
  let relevant := (questions s.rows).filter fun c => c.2 == s.field.length || mentioned t c.2
  guard (relevant.length ≤ 12)
  allowed q (cost + (designCost t (relevant.length+1) s []).1)

end Work
