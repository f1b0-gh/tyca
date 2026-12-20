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

def history (s : Study) (t : Rule) (q v : Value) : Option Unit := do
  keys v ["initial","steps","current"]
  guard ((← text v "initial") == (← valuation s t))
  let events ← array q "events"
  let ids ← events.mapM (text · "id")
  let steps ← array v "steps"
  guard (ids.Nodup ∧ events.length = steps.length)
  let mut live : List (String × Cell) := []
  let mut cost := Work.infer s t + events.length
  let mut now := s
  for (e,a) in events.zip steps do
    keys a ["event","finding","justified"]
    let id ← text e "id"
    guard (nonblank id && (← text a "event") == id)
    let op ← e.get "operation"
    let kind ← text op "kind"
    let mut why := none
    match kind with
    | "announce" =>
      let claim ← text op "claim"
      guard (findings.contains claim)
      why := some (claim == (← valuation now t))
    | "observe" =>
      let c ← locate s (← op.get "measurement")
      let r ← now.rows[c.1]?
      guard ((r.x ++ [r.y])[c.2]? == some 2)
      now := {now with rows := answer now.rows c (← bit op "value").toNat}
      live := (id,c) :: live
    | "withdraw" | "correct" =>
      let old ← text op "previous"
      let (_,c) ← live.find? (·.1 == old)
      live := live.filter (·.1 != old)
      let mut x := 2
      if kind == "correct" then
        x := (← bit op "value").toNat
        live := (id,c) :: live
      now := {now with rows := answer now.rows c x}
    | _ => none
    if why.isNone then cost := cost + s.rows.length + Work.infer now t
    guard ((← flag a "justified") == why && (← text a "finding") == (← valuation now t))
  Work.allowed q cost
  Reports.inference now t (← v.get "current")
end Research
