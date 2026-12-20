import Named
import Projection

/-! Interpretation of saved claims. All lookups start from the decoded
    document, including the identifiers used by local and grouped claims. -/
namespace Bindings
open Document Analysis Named

def count (v : Value) : Option (Nat × Nat) := do
  guard ((← v.fields).length == 2)
  return (← nat v "hits", ← nat v "support")

def bool : Value → Option Bool
  | .bool b => some b
  | _ => none

def nullable {α : Type} (f : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | v => (f v).map some

def validatesScore (s : Study) (t : Rule) (v : Value) : Option Unit := do
  guard (!s.whole || s.rows.all eligible)
  guard (t.all (fun l => l.length == s.field.length))
  fieldValid s (← v.get "field")
  let ms := matched s.rows t
  guard ((← strings (← v.get "matched")) == (← rowIds s ms))
  guard ((← strings (← v.get "successful")) == (← rowIds s (positive ms)))
  let (consistency,positives,pass) := compute s.rows t s.p s.q s.k
  guard ((← count (← v.get "consistency")) == consistency)
  guard ((← nullable bool (← v.get "passes")) == pass)
  let coverage ← nullable count (← v.get "coverage")
  guard (coverage == if positives == 0 then none else some (consistency.1, positives))

def findings := ["inapplicable","insufficient_support","uncertain_support",
                 "proved","refuted","underdetermined"]

def conclusion (d : Value) : Option String := do
  let status ← text d "status"
  if status == "supported" then
    let verdict ← text d "verdict"
    guard ((findings.drop 3).contains verdict)
    return verdict
  guard ((findings.take 3).contains status)
  return status

def checkConclusion (s : Study) (t : Rule) (report : Value) : Option Unit := do
  let actual ← conclusion (← report.get "decision")
  guard (some actual == findings[finding t s.p s.q s.k s.whole s.rows]?)

theorem justified {s : Study} {t : Rule} {v : Value} (h : checkConclusion s t v = some ()) :
    (v.get "decision" >>= conclusion) =
      findings[finding t s.p s.q s.k s.whole s.rows]? := by
  simp [checkConclusion,guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,hd,_,hc,he⟩ := h
  rw [hd,← he]
  exact hc

def validatesInference (s : Study) (t : Rule) (v : Value) : Option Unit := do
  guard (t.all (fun l => l.length == s.field.length))
  fieldValid s (← v.get "field")
  checkConclusion s t v
  let d ← v.get "decision"
  let support ← v.get "support"
  if s.whole && !s.rows.all eligible then
    let .null := support | none
    return ()
  let es := s.rows.filter eligible
  let cells ← (← (← support.get "cells").list).mapM Value.natural
  guard (Wire.projects es t cells)
  let ds := es.map (alternatives · t)
  let (lo,hi) := supportRange ds
  guard ((← nat support "min_matches") == lo && (← nat support "max_matches") == hi)
  let optionalRows := ((es.zip cells).filter (fun p => p.2 ≥ 6)).map Prod.fst
  guard ((← strings (← support.get "optional_cases")) == (← rowIds s optionalRows))
  if s.k ≤ lo then
    guard ((← count (← (← d.get "lower").get "consistency")) == endpoint ds low)
    guard ((← count (← (← d.get "upper").get "consistency")) == endpoint ds high)

def restrict (s : Study) (ids : List String) : Option Study := do
  guard (ids.Nodup ∧ ids.all s.ids.contains)
  let rows := s.rows.filter fun r => (s.ids[r.id]?).any ids.contains
  return {s with rows}

def binary (r : Record) (s : Study) : Option Unit := do
  let v := r.result
  match r.op with
  | "fit" =>
    let cells ← (← (← v.get "cells").list).mapM count
    let ys ← (← (← v.get "labels").list).mapM bool
    guard (cells == table s.rows s.field.length)
    guard (ys == labels s.rows s.field.length s.p s.q s.k)
    validatesScore s (← rule (← v.get "cover")) (← v.get "score")
  | "cover" =>
    if text v "status" == some "covered" then
      validatesScore s (← rule (← v.get "cover")) (← v.get "score")
  | "score" => validatesScore s (← rule (← r.request.get "rule")) v
  | "audit" => validatesScore s (← rule (← r.request.get "rule")) (← v.get "score")
  | "search" =>
    let items ← (← v.get "terms").list
    let terms ← rule (.arr (← items.mapM (·.get "term")))
    guard (terms == candidates s "search")
    for (item,t) in items.zip terms do
      guard ((← count (← item.get "consistency")) == counts s.rows [t])
  | "infer" => validatesInference s (← rule (← r.request.get "rule")) v
  | "extend" =>
    let t ← rule (← r.request.get "rule")
    let src ← restrict s (← strings (← r.request.get "source"))
    validatesInference src t (← v.get "local")
    validatesInference s t (← v.get "target")
  | "register" =>
    let groups ← (← r.request.get "groups").list
    let rules ← (← (← r.request.get "rules").list).mapM rule
    let assessments ← (← v.get "assessments").list
    guard (assessments.length == groups.length * rules.length)
    for (g,i) in groups.zipIdx do
      let src ← restrict s (← strings (← g.get "cases"))
      for (t,j) in rules.zipIdx do
        validatesInference src t (← assessments[i*rules.length+j]?)
  | "design" | "history" =>
    let t ← rule (← r.request.get "rule")
    guard ((← text v "initial") == (← findings[finding t s.p s.q s.k s.whole s.rows]?))
  | "inspect" | "certify" | "import_csv" => pure ()
  | _ => none

def check (r : Record) : Bool := (do
  let problem ← (if r.op == "import_csv" then r.result else r.request).get "problem"
  let s ← Named.project problem
  binary r s).isSome

/-- A direct link between the two strings in the evidence document,
    the study derived from it, and the mathematical decision. -/
theorem inference {raw : String} {r : Record}
    (decoded : read raw = some r) (op : r.op = "infer") (checked : check r = true) :
    r.request.get "op" = some (.str "infer") ∧
    ∃ s t, (r.request.get "problem" >>= Named.project) = some s ∧
      (r.request.get "rule" >>= rule) = some t ∧
      (r.result.get "decision" >>= conclusion) =
        findings[finding t s.p s.q s.k s.whole s.rows]? := by
  refine ⟨by simpa [op] using (paired raw r decoded).2.1,?_⟩
  simp [check,op,binary,Option.isSome_iff_exists,Option.bind_eq_some_iff] at checked
  obtain ⟨_,_,hp,s,hs,_,ht,t,hr,valid⟩ := checked
  refine ⟨s,t,by rw [hp]; exact hs,by rw [ht]; exact hr,?_⟩
  cases hc : checkConclusion s t r.result with
  | some _ => exact justified hc
  | none => simp [validatesInference,hc] at valid

def policy (v : Value) : Option (Nat × Nat × Nat) := do
  let fields ← v.get "policy"
  return (← nat fields "numerator", ← nat fields "denominator", ← nat fields "min_support")

def level (ls : List String) (x : String) : Option Nat := do
  guard (ls.contains x)
  return ls.idxOf x + 1

def categories (ls : List String) (v : Value) := do
  (← strings v).mapM (level ls)

def multiCell (levels : List String) (v : Value) : Option (List Nat × Option (List Nat)) := do
  let raw ← nullable Value.string ((v.get "raw").getD .null)
  let domain ← nullable (categories levels) ((v.get "defined").getD .null)
  let possible ← match raw with
    | some x => do pure [← level levels x]
    | none => match v.get "compatible" with
      | none | some .null => levels.mapM (level levels)
      | some compatible => categories levels compatible
  return (possible,domain)

def nominal (problem : Value) : Option (List (List String) × List MultiRow) := do
  let columns ← (← problem.get "conditions").list
  let levels ← columns.mapM fun c => do strings (← c.get "levels")
  let cases ← (← problem.get "cases").list
  let data ← cases.zipIdx.mapM fun (c,i) => do
    let values ← (← c.get "values").list
    guard (values.length == levels.length)
    let cells ← (levels.zip values).mapM fun (ls,v) => multiCell ls v
    return MultiRow.mk i (cells.map Prod.fst) (cells.map Prod.snd) (← code (← c.get "outcome"))
  return (levels,data)

def view (r : MultiRow) := (r.id,r.possible,r.domains,r.y)

def predicate (levels : List (List String)) (v : Value) (recode : Bool) :
    Option (List (List Nat)) := do
  let xs ← v.list
  guard (xs.length == levels.length)
  (levels.zip xs).mapM fun (ls,x) => do
    if recode then return (← nullable (categories ls) x).getD []
    (← nullable Value.string x).toList.mapM (level ls)

def checkNominal (r : Record) (data : List MultiRow) (sizes : List Nat)
    (p q k : Nat) (whole : Bool) : Option Unit := do
  let problem ← r.request.get "problem"
  let (levels,rs) ← nominal problem
  guard (sizes == levels.map List.length && rs.map view == data.map view)
  guard ((← policy problem) == (p,q,k) && ((← text problem "scope") == "all") == whole)
  if r.op != "mv_search" then
    let key := if r.op == "mv" then "term" else "predicates"
    let sets ← predicate levels (← r.request.get key) (r.op == "recode")
    let ids ← (← (← problem.get "cases").list).mapM (text · "id")
    let columns ← (← (← problem.get "conditions").list).mapM (·.get "column")
    let names ← columns.mapM (text · "name")
    let outcome ← problem.get "outcome"
    let regimes ← (outcome :: columns).mapM (text · "regime")
    let regime := if regimes.contains "theoretical" then "theoretical"
                  else if regimes.contains "protocol" then "protocol" else "definitional"
    let s : Study := ⟨ids,recode rs sets,names,← text outcome "name",regime,p,q,k,whole⟩
    let t := multiRule (sets.map List.length)
    validatesInference s t (← r.result.get "inference")
    match ← r.result.get "score" with
    | .null => pure ()
    | score => validatesScore s t score

def degree (v : Value) : Option Nat := do
  match (← v.string).toList with
  | ['0'] => some 0
  | ['1'] => some 1000000
  | whole::'.'::frac =>
    guard (whole == '0' || whole == '1')
    guard (0 < frac.length ∧ frac.length ≤ 6)
    guard (frac.all Char.isDigit)
    let n := frac.foldl (fun x c => 10*x + (c.toNat - 48)) 0
    let scaled := (if whole == '1' then 1000000 else 0) + n * 10^(6-frac.length)
    guard (scaled ≤ 1000000)
    return scaled
  | _ => none

def checkFuzzyData (r : Record) (data : List (List Nat × Nat × Nat))
    (p q k : Nat) : Option Unit := do
  let problem ← r.request.get "problem"
  guard ((← policy problem) == (p,q,k))
  let cases ← (← problem.get "cases").list
  let xs ← cases.mapM fun c => do
    let values ← (← (← c.get "values").list).mapM degree
    return (values, ← degree (← c.get "outcome"), ← degree (← c.get "weight"))
  guard (xs == data)

#print axioms inference
end Bindings
