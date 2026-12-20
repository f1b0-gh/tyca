import Work

/-! Independent obligations for nested reports. Unknown observations must
    be accounted for exactly once in a completion. -/
namespace Reports
open Document Analysis Named Bindings

def keys (v : Value) (ks : List String) : Option Unit := do
  let fields ← v.fields
  guard (ks.length == fields.length && ks.all (fun k => (v.get k).isSome))

def array (v : Value) (k : String) := v.get k >>= Value.list
def texts (v : Value) (k : String) := v.get k >>= strings
def bit (v : Value) (k : String) := v.get k >>= bool
def flag (v : Value) (k : String) := v.get k >>= nullable bool
def optName (v : Value) (k : String) := v.get k >>= nullable Value.string
def nullValue : Value → Bool | .null => true | _ => false
def nonblank (s : String) : Bool :=
  s.toList.any fun c => let i := c.toNat
    !(decide (9 ≤ i ∧ i ≤ 13) || decide (8192 ≤ i ∧ i ≤ 8202) ||
      [32,133,160,5760,8232,8233,8239,8287,12288].contains i)

def single (v : Value) : Option Term := do
  let [t] ← rule (.arr [v]) | none
  return t

def score (s : Study) (t : Rule) (v : Value) : Option Unit := do
  keys v ["field","matched","successful","consistency","coverage","passes"]
  validatesScore s t v

def valuation (s : Study) (t : Rule) : Option String :=
  findings[finding t s.p s.q s.k s.whole s.rows]?

def available (s : Study) := !s.whole || s.rows.all eligible

def fill (s : Study) (rs : List Row) (t : Rule) (v : Value) : Option Unit := do
  keys v ["consistency","fills"]
  let fs ← array v "fills"
  let unknown := rs.filter (!observed ·)
  guard (fs.length == unknown.length)
  let filled ← (unknown.zip fs).mapM fun (r,f) => do
    keys f ["case","configuration","outcome"]
    guard ((← text f "case") == (← s.ids[r.id]?))
    let xs ← (← text f "configuration").toList.mapM fun
      | '1' => some 1
      | '0' => some 0
      | _ => none
    return Row.mk r.id xs (← bit f "outcome").toNat
  let actual := rs.map fun r => (filled.find? (·.id == r.id)).getD r
  guard (fillMatches rs actual && counts actual t == (← count (← v.get "consistency")))

def pending (s : Study) (t : Rule) :=
  (s.rows.filter eligible).filter fun r => r.y == 2 && !(alternatives r t).contains .skip

def stop (s : Study) (t : Rule) (v : Value) : Option Unit := do
  keys v ["outcome_cases","yes_needed","no_needed"]
  let ds := (s.rows.filter eligible).map (alternatives · t)
  let (lo,hi) := supportRange ds
  guard (lo == hi && valuation s t == some "underdetermined")
  let needed := (s.p * lo + s.q - 1) / s.q
  guard ((← texts v "outcome_cases") == (← rowIds s (pending s t)))
  guard ((← nat v "yes_needed") == needed - (endpoint ds low).1)
  guard ((← nat v "no_needed") == (endpoint ds high).1 - needed + 1)

def inference (s : Study) (t : Rule) (v : Value) : Option Unit := do
  keys v ["field","support","decision"]
  validatesInference s t v
  let d ← v.get "decision"
  let status ← text d "status"
  if available s then
    keys (← v.get "support") ["min_matches","max_matches","optional_cases","cells"]
  if status != "supported" then return ← keys d ["status"]
  keys d ["status","verdict","lower","upper","stop"]
  let es := s.rows.filter eligible
  fill s es t (← d.get "lower")
  fill s es t (← d.get "upper")
  let ds := es.map (alternatives · t)
  let value ← d.get "stop"
  if (← text d "verdict") == "underdetermined" && (supportRange ds).1 == (supportRange ds).2 then
    stop s t value
  else guard (nullValue value)

def verdictOf (s : Study) (t : Rule) := (valuation s t).filter fun x =>
  !["insufficient_support","uncertain_support"].contains x

def extension (s : Study) (t : Rule) (q v : Value) : Option Unit := do
  keys v ["local","target","preserved"]
  let ids ← texts q "source"
  guard (!ids.isEmpty)
  let src ← restrict s ids
  Work.allowed q (Work.infer src t + Work.infer s t)
  inference src t (← v.get "local")
  inference s t (← v.get "target")
  guard ((← optName v "preserved") ==
    if verdictOf src t == some "proved" then verdictOf s t else none)

def register (s : Study) (q v : Value) : Option Unit := do
  keys v ["assessments","entries","all_resolved","all_replicated"]
  let groups ← array q "groups"
  let rules ← (← array q "rules").mapM rule
  let gs ← groups.mapM (texts · "cases")
  let names ← groups.mapM (text · "name")
  guard (s.whole && groups.length ≥ 2 && !rules.isEmpty && gs.all (!·.isEmpty))
  guard (names.Nodup ∧ gs.flatten.Nodup ∧ gs.flatten.length = s.ids.length)
  let subs ← gs.mapM (restrict s)
  let answers ← array v "assessments"
  let entries ← array v "entries"
  let m := rules.length
  let n := groups.length
  guard (answers.length == n*m && entries.length == n*(n-1)*m)
  let cost := (subs.map (fun g => (rules.map (Work.infer g)).sum)).sum
  Work.allowed q (entries.length + n*s.rows.length + cost)
  let mut findings := []
  for (sub,i) in subs.zipIdx do
    for (t,j) in rules.zipIdx do
      inference sub t (← answers[i*m+j]?)
      findings := verdictOf sub t :: findings
  let vs := findings.reverse
  let mut idx := 0
  for i in List.range n do
    for j in List.range n do
      if i != j then
        for b in List.range m do
          let entry ← entries[idx]?
          keys entry ["source","target","replicated"]
          let a := i*m+b
          let z := j*m+b
          guard ((← nat entry "source") == a && (← nat entry "target") == z)
          guard ((← bit entry "replicated") == ((← vs[a]?) == some "proved" && (← vs[z]?) == some "proved"))
          idx := idx + 1
  guard ((← bit v "all_resolved") == vs.all (fun x => x == some "proved" || x == some "refuted"))
  guard ((← bit v "all_replicated") == vs.all (· == some "proved"))

def certify (s : Study) (t : Term) (v : Value) : Option Unit := do
  guard (s.p == s.q && t.length == s.field.length)
  let status ← text v "status"
  let rs := s.rows.filter eligible
  if !available s then
    keys v ["status","outside"]
    guard (status == "inapplicable")
    guard ((← readExclusions (← v.get "outside")) == (← exclusions s (s.rows.filter (!eligible ·)) 3))
    return ()
  if !rs.all observed then
    keys v ["status","missing"]
    guard (status == "incomplete")
    guard ((← readExclusions (← v.get "missing")) == (← exclusions s (rs.filter (!observed ·)) 2))
    return ()
  let ms := matched rs [t]
  if ms.length < s.k then
    keys v ["status","matched"]
    guard (status == "insufficient_support" && (← texts v "matched") == (← rowIds s ms))
    return ()
  let bad := ms.filter (·.y == 0)
  if !bad.isEmpty then
    keys v ["status","cases"]
    guard (status == "counterexample" && (← texts v "cases") == (← rowIds s bad))
    return ()
  keys v ["status","support","outside_success","literals","irredundant"]
  guard (status == "certified" && (← texts v "support") == (← rowIds s ms))
  let other := (rs.find? fun r => r.y == 1 && !accepts t r.x).bind fun r => s.ids[r.id]?
  guard ((← optName v "outside_success") == other)
  let witnesses ← v.get "literals"
  guard ((← witnesses.fields).length == Work.weight t)
  let failure := fun a => (rs.find? (fun r => r.y == 0 && accepts a r.x)).bind (fun r => s.ids[r.id]?)
  let mut essential := true
  for (x,i) in t.zipIdx do
    if x != 0 then
      let w ← witnesses.get (← s.field[i]?)
      keys w ["alone_fails","deletion_fails","inus"]
      let alone := failure ((List.replicate t.length 0).set i x)
      let deletion := failure (t.set i 0)
      guard ((← optName w "alone_fails") == alone && (← optName w "deletion_fails") == deletion)
      guard ((← bit w "inus") == (alone.isSome && deletion.isSome && other.isSome))
      essential := essential && deletion.isSome
  guard ((← bit v "irredundant") == essential)
end Reports
