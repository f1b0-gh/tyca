import Reports

namespace Research
open Document Analysis Named Bindings Reports

def locate (s : Study) (m : Value) : Option Cell := do
  keys m ["case","column"]
  let i := s.ids.idxOf (← text m "case")
  let j := (s.field ++ [s.outcome]).idxOf (← text m "column")
  guard (i < s.ids.length ∧ j ≤ s.field.length)
  return (i,j)

def strategy (t : Rule) : Nat → Study → Value → Option Nat
  | 0, _, _ => none
  | n+1, s, v => do
    let a := finding t s.p s.q s.k s.whole s.rows
    match ← text v "kind" with
    | "decided" =>
      keys v ["kind","finding"]
      guard (resolved a && (← text v "finding") == (← findings[a]?))
      return 0
    | "count" =>
      keys v ["kind","stop"]
      stop s t (← v.get "stop")
      return (pending s t).length
    | "ask" =>
      keys v ["kind","measurement","zero","one"]
      let c ← locate s (← v.get "measurement")
      guard (!resolved a && (questions s.rows).contains c)
      let l ← strategy t n {s with rows := answer s.rows c 0} (← v.get "zero")
      let r ← strategy t n {s with rows := answer s.rows c 1} (← v.get "one")
      return 1 + max l r
    | _ => none

def design (s : Study) (t : Rule) (v : Value) : Option Unit := do
  keys v ["initial","worst_case","strategy"]
  let ev := finding t s.p s.q s.k s.whole
  guard ((← text v "initial") == (← valuation s t))
  let d ← strategy t 13 s (← v.get "strategy")
  guard ((← nat v "worst_case") == d)
  guard (within ev d s.rows && (d == 0 || !within ev (d-1) s.rows))

/- A history is evaluated from left to right. Corrections replace a live ID.
   A hypothetical withdrawal restores an unknown, never a superseded value. -/
abbrev Evidence := String × Cell
abbrev Split := List Evidence × List Evidence

def partitions : List Evidence → List Split
  | [] => [([],[])]
  | a::xs =>
    let rest := partitions xs
    rest.map (fun x => (a::x.1,x.2)) ++ rest.map (fun x => (x.1,a::x.2))

structure Frame where
  rows : List Row
  live : List Evidence := []
  spent : Nat := 0
  space : Nat := 0

def start (s : Study) (t : Rule) : Frame :=
  { rows := s.rows, spent := Work.infer s t }

-- Explanation tables contain at most twelve live IDs. Use structural
-- recursion so that the kernel can reduce the ordering on literal inputs.
def insertFact (a : Evidence) : List Evidence → List Evidence
  | [] => [a]
  | b::bs => if a.1 ≤ b.1 then a::b::bs else b::insertFact a bs

def ordered (x : Frame) := x.live.foldr insertFact []

def removeFacts (rs : List Row) (facts : List Evidence) :=
  facts.foldl (fun rows f => answer rows f.2 2) rs

def result (s : Study) (t : Rule) (rs : List Row) : String :=
  (valuation {s with rows := rs} t).getD ""

structure Scenario where
  retained : List String
  withdrawn : List String
  finding : String
  minimalSupport : Bool
  minimalWithdrawal : Bool
  deriving DecidableEq

structure Step where
  event : String
  finding : String
  justified : Option Bool
  scenarios : Option (List Scenario)
  deriving DecidableEq

def readScenario (v : Value) : Option Scenario := do
  keys v ["retained","withdrawn","finding","minimal_support","minimal_withdrawal"]
  return ⟨← texts v "retained", ← texts v "withdrawn", ← text v "finding",
          ← bit v "minimal_support", ← bit v "minimal_withdrawal"⟩

def readStep (v : Value) : Option Step := do
  let opts ← match v.get "scenarios" with
    | none => do keys v ["event","finding","justified"]; pure none
    | some a => do
      keys v ["event","finding","justified","scenarios"]
      pure (some (← (← a.list).mapM readScenario))
  return ⟨← text v "event", ← text v "finding", ← flag v "justified", opts⟩

def readSteps (v : Value) : Option (List Step) := do
  (← array v "steps").mapM readStep

def smaller (a b : List Evidence) := decide (a.Sublist b ∧ a ≠ b)

def mark (actual : String) (table : List (Split × String)) (r : Split × String) : Scenario :=
  let same := r.2 == actual
  ⟨r.1.1.map Prod.fst, r.1.2.map Prod.fst, r.2,
    same && table.all (fun o => !(o.2 == actual && smaller o.1.1 r.1.1)),
    !same && table.all (fun o => !(o.2 != actual && smaller o.1.2 r.1.2))⟩

def trial (s : Study) (t : Rule) (x : Frame) (p : Split) :=
  (p, result s t (removeFacts x.rows p.2))

def explain (s : Study) (t : Rule) (x : Frame) : List Scenario :=
  let table := (partitions (ordered x)).map (trial s t x)
  table.map (mark (result s t x.rows) table)

def explanationCost (s : Study) (t : Rule) (x : Frame) : Nat :=
  ((partitions (ordered x)).map fun p =>
    1 + x.live.length + x.rows.length +
      Work.infer {s with rows := removeFacts x.rows p.2} t).sum

def change (s : Study) (t : Rule) (x : Frame) (e : Value) : Option Frame := do
  let id ← text e "id"
  guard (nonblank id)
  let op ← e.get "operation"
  let kind ← text op "kind"
  let y := {x with spent := x.spent + 1}
  let update := fun (c : Cell) (v : Nat) (live : List Evidence) =>
    let rows := answer x.rows c v
    { y with rows, live, spent := y.spent + x.rows.length + Work.infer {s with rows} t }
  match kind with
  | "announce" =>
    guard (findings.contains (← text op "claim"))
    return y
  | "explain" =>
    guard (x.live.length ≤ 12)
    let space := x.space + (256 + (x.live.map (fun f => f.1.utf8ByteSize)).sum) * 2^x.live.length
    guard (space ≤ 16 * 1024 * 1024)
    return {y with spent := y.spent + explanationCost s t x, space}
  | "observe" =>
    let c ← locate s (← op.get "measurement")
    let r ← x.rows[c.1]?
    guard ((r.x ++ [r.y])[c.2]? == some 2)
    return update c (← bit op "value").toNat ((id,c)::x.live)
  | "withdraw" | "correct" =>
    let old ← text op "previous"
    let (_,c) ← x.live.find? (·.1 == old)
    let live := x.live.filter (·.1 != old)
    if kind == "correct" then
      return update c (← bit op "value").toNat ((id,c)::live)
    return update c 2 live
  | _ => none

def eventKind (e : Value) := e.get "operation" >>= (text · "kind")

def announcement (e : Value) : Option String :=
  if eventKind e == some "announce" then e.get "operation" >>= (text · "claim")
  else none

def describe (s : Study) (t : Rule) (x y : Frame) (e : Value) : Step :=
  ⟨(text e "id").getD "", result s t y.rows,
    (announcement e).map (· == result s t x.rows),
    if eventKind e == some "explain" then some (explain s t x) else none⟩

def run (s : Study) (t : Rule) (x : Frame) : List Value → Option (List Step × Frame)
  | [] => some ([], x)
  | e::es => do
    let y ← change s t x e
    let (steps, last) ← run s t y es
    return (describe s t x y e :: steps, last)

def history (s : Study) (t : Rule) (q v : Value) : Option Unit := do
  keys v ["initial","steps","current"]
  guard (text v "initial" = some (result s t s.rows))
  let events ← array q "events"
  let ids ← events.mapM (text · "id")
  guard ids.Nodup
  let (steps, last) ← run s t (start s t) events
  Work.allowed q last.spent
  guard (readSteps v = some steps)
  let current ← v.get "current"
  let final := {s with rows := last.rows}
  checkConclusion final t current
  Reports.inference final t current

end Research
