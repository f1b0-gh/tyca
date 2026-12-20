import Calibrated

namespace Nominal
open Document Analysis Named Bindings Reports Diagnostics

def gap (s : Study) (good extra : List Row) (v : Value) : Option Unit := do
  keys v ["genuine","structural","pooled","delta","crossing"]
  let tally := fun rs => ((positive rs).length,rs.length)
  let a := tally good
  let b := tally (good ++ extra)
  guard ((← count (← v.get "genuine")) == a && (← count (← v.get "structural")) == tally extra)
  guard ((← count (← v.get "pooled")) == b)
  let (n,d) := difference b a
  ratio (← v.get "delta") n d
  let pass := passes s.p s.q s.k
  guard ((← flag v "crossing") == if a.2 < s.k then none else some (pass a != pass b))

def columns (s : Study) (levels sets : List (List String)) (cases : List Value) (v : Value) :
    Option Unit := do
  let cs ← array v "columns"
  let gaps ← v.get "zero_gaps"
  guard ((← gaps.fields).length == (sets.filter (· == ["0"])).length)
  guard (cs.length == levels.length)
  for (ls,i) in levels.zipIdx do
    let name ← s.field[i]?
    let c ← cs[i]?
    keys c ["column","outside","structural_zeros","nesting_violations"]
    guard ((← text c "column") == name)
    let violations ← array c "nesting_violations"
    let mut z := 0
    let mut out := []
    let mut structural := []
    let mut good := []
    let mut extra := []
    for (r,raw) in s.rows.zip cases do
      let id ← s.ids[r.id]?
      let cell ← (← array raw "values")[i]?
      if let some ds ← nullable strings ((cell.get "defined").getD .null) then
        if optName cell "raw" == some (some "0") then
          if !ds.contains "0" then structural := id :: structural
          if r.y < 2 && (r.x.set i 1).all (· == 1) then
            if ds.contains "0" then good := r :: good else extra := r :: extra
        for (lo,hi) in ls.zip ls.tail do
          if ds.contains hi && !ds.contains lo then
            let a ← violations[z]?
            keys a ["case","lower","higher"]
            guard ((← text a "case") == id && (← text a "lower") == lo && (← text a "higher") == hi)
            z := z + 1
      else out := id :: out
    guard (z == violations.length && (← texts c "outside") == out.reverse)
    guard ((← texts c "structural_zeros") == structural.reverse)
    if sets[i]? == some ["0"] then gap s good extra (← gaps.get name)

def question (s : Study) (t : Rule) (sets : List (List String)) (ids : List String) (v : Value) :
    Option Unit := do
  if valuation s t != some "underdetermined" || s.rows.any (·.y == 2) then
    return ← guard (nullValue v)
  let [id] := ids | return ← guard (nullValue v)
  let r ← s.rows[s.ids.idxOf id]?
  let [(_,i)] := r.x.zipIdx.filter (fun (x,i) => x == 2 && sets[i]? != some [])
    | return ← guard (nullValue v)
  keys v ["case","column","included","if_yes","if_no"]
  guard ((← text v "case") == id && (← text v "column") == (← s.field[i]?))
  guard ((← texts v "included") == (← sets[i]?))
  for (key,b) in [("if_yes",1),("if_no",0)] do
    let after := {s with rows := answer s.rows (r.id,i) b}
    guard ((← text v key) == (← valuation after t))

def check (r : Record) : Option Unit := do
  let v := r.result
  let problem ← r.request.get "problem"
  let (ls,data) ← nominal problem
  let sizes := ls.map List.length
  guard (ls.all fun xs => !xs.isEmpty && decide xs.Nodup && xs.all nonblank)
  let cases ← array problem "cases"
  for c in cases do
    for cell in ← array c "values" do
      let ds ← nullable strings ((cell.get "defined").getD .null)
      if let some domain := ds then guard domain.Nodup
      if let some xs ← nullable strings ((cell.get "compatible").getD .null) then
        guard (ds.isSome && !xs.isEmpty && decide xs.Nodup && nullValue ((cell.get "raw").getD .null))
  let (p,q,k) ← policy problem
  let whole := (← text problem "scope") == "all"
  let ids ← cases.mapM (text · "id")
  if r.op == "mv_search" then
    let items ← v.list
    let ts ← items.mapM fun a => do
      keys a ["term","consistency","eligible"]
      let t := (← predicate ls (← a.get "term") false).map (·.headD 0)
      let rs := Analysis.project data t
      guard ((← count (← a.get "consistency")) == counts rs (multiRule t))
      guard ((← texts a "eligible") == (← (rs.filter eligible).mapM fun x => ids[x.id]?))
      return t
    return ← Calibrated.search r.request sizes data.length ts (multiPass data p q k whole)
  keys v ["columns","inference","score","question","stable_matches","zero_gaps"]
  let key := if r.op == "mv" then "term" else "predicates"
  let given ← r.request.get key
  let sets ← predicate ls given (r.op == "recode")
  let labels ← (← given.list).mapM fun x => do
    if nullValue x then return []
    if r.op == "mv" then return [← x.string]
    let a ← strings x
    guard (!a.isEmpty && decide a.Nodup)
    return a
  let cols ← (← array problem "conditions").mapM (·.get "column")
  let names ← cols.mapM (text · "name")
  let y ← problem.get "outcome"
  let regimes ← (y :: cols).mapM (text · "regime")
  let regime := if regimes.contains "theoretical" then "theoretical"
                else if regimes.contains "protocol" then "protocol" else "definitional"
  let s : Study := ⟨ids,recode data sets,names,← text y "name",regime,p,q,k,whole⟩
  let t := multiRule (sets.map List.length)
  Work.allowed r.request (Work.infer s t)
  columns s ls labels cases v
  let inf ← v.get "inference"
  Reports.inference s t inf
  let score ← v.get "score"
  let stable ← flag v "stable_matches"
  let wanted ← v.get "question"
  if available s then
    Reports.score s t score
    let uncertain ← texts (← inf.get "support") "optional_cases"
    guard (stable == some uncertain.isEmpty)
    question s t labels uncertain wanted
  else guard (nullValue score && stable.isNone && nullValue wanted)

end Nominal
