import Document
import EdgeOrder

/-! Derive the signed refit rows from the release itself. No association
    of a margin with its endpoints is supplied by the certificate author. -/
namespace Release
open Document Refit

def rising : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => if i % 2 == 1 then rising n (i/2) else !rising n (i/2)

theorem direction (n : Nat) (i : Cube n) : rising n (vertex n i) = up n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,i⟩ := i
    cases b <;> simp [rising,vertex,up,show (2 * vertex n i + 1) / 2 = vertex n i by omega,
      show (2 * vertex n i + 1) % 2 = 1 by omega,ih]

def num (v : Value) (key : String) := v.get key >>= Value.natural
def integer (v : Value) (key : String) := v.get key >>= Value.number
def ints (v : Value) (key : String) : Option (List Int) := do
  (← (← v.get key).list).mapM Value.number

def pair (v : Value) : Option (Int × Int) := do
  return (← integer v "lo",← integer v "hi")

def prepare (release : Value) (n : Nat) (base : List Int) : Option (List Row × Int) := do
  let sizes ← (← (← release.get "sizes").list).mapM Value.natural
  let target := (← (← release.get "target").string).toList
  guard (sizes.length == base.length && target.length == sizes.length)
  let policy ← release.get "policy"
  let p ← num policy "numerator"
  let q ← num policy "denominator"
  let k ← num policy "min_support"
  guard (0 < k ∧ 0 < q ∧ p ≤ q)
  let source ← match (release.get "source").getD .null with
    | .null => some (List.replicate sizes.length (0,0))
    | .arr cells => cells.mapM fun c => do return (← num c "hits", ← num c "support")
    | _ => none
  guard (source.length == sizes.length)
  let rows ← sizes.zipIdx.mapM fun (size,i) => do
    let (a,b) ← source[i]?
    let y ← target[i]?
    guard (k ≤ size ∧ a ≤ b ∧ b ≤ size ∧ (y == '0' || y == '1'))
    return Row.mk (← base[i]?) (rising n i) a (a+size-b : Nat) ((size*p+q-1)/q : Nat) (y == '1')
  return (rows,← sizes.getLast?)

def witness (rows : List Row) (z : Option Int) (v : Value) : Option Unit := do
  match z with
  | none => let .null := v | none; pure ()
  | some x =>
    let hits := rows.map fun r => atCount r.base r.rising x
    let labels := String.ofList ((rows.zip hits).map fun (r,y) =>
      if r.threshold ≤ y then '1' else '0')
    guard ((← integer v "z") == x)
    guard ((← ints v "hits") == hits)
    guard ((← (← v.get "labels").string) == labels)

def check (r : Record) : Option Unit := do
  guard (r.op == "refit")
  let release ← r.request.get "release"
  let n := (← (← release.get "conditions").list).length
  let v := r.result
  let base ← ints v "base"
  let edges ← ints release "edges"
  guard (base.length == 2^n && base.getLast? == some 0)
  guard (totals n (readCounts base) == edges)
  let (rows,last) ← prepare release n base
  let feasible := interval rows false (0,last)
  let target := interval rows true (0,last)
  guard (feasible.1 ≤ feasible.2)
  guard ((← pair (← v.get "feasible")) == feasible)
  guard ((← pair (← v.get "target")) == target)
  let verdict := if target.2 < target.1 then "refuted" else
    if target == feasible then "proved" else "underdetermined"
  guard ((← (← v.get "verdict").string) == verdict)
  let outside := if feasible.1 < target.1 then feasible.1 else feasible.2
  witness rows (some feasible.1) (← v.get "first")
  witness rows (if verdict == "refuted" then none else some target.1) (← v.get "supporting")
  witness rows (if verdict == "proved" then none else some outside) (← v.get "opposing")
  let blocks ← (← v.get "blocks").list
  let ranges ← blocks.mapM fun b => do pair (← b.get "range")
  guard ((ranges.head?.map Prod.fst) == some feasible.1)
  guard ((ranges.getLast?.map Prod.snd) == some feasible.2)
  let changes := (ranges.drop 1).map Prod.fst
  guard (changes == (ranges.dropLast.map fun x => x.2 + 1))
  guard (ranges.all (fun x => x.1 ≤ x.2))
  let cuts := (rows.map Refit.split).filter (fun x => decide (feasible.1 < x ∧ x ≤ feasible.2))
  guard (cuts.all changes.contains && changes.all cuts.contains)
  for (block,i) in blocks.zipIdx do
    let start := (← ranges[i]?).1
    let indices := (rows.zipIdx.filter (fun x => Refit.split x.1 == start)).map Prod.snd
    let flips ← (← (← block.get "flip").list).mapM Value.natural
    guard (flips == if i == 0 then [] else indices)
  let qs := if target.2 < target.1 then [] else
    [target.1,target.2+1].filter fun x => decide (feasible.1 < x ∧ x ≤ feasible.2)
  guard ((← ints v "ask_at_least") == qs)
  let cost := if changes.isEmpty then 0 else changes.length.log2 + 1
  guard ((← num v "identify_queries") == cost)

#print axioms direction
end Release
