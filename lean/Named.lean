import Analysis
import Document

/-! Resolve a named binary field in request order. Keep the case names
    alongside the numerical rows so the report must account for every case. -/
namespace Named
open Analysis Document

def strings (v : Value) : Option (List String) := v.list >>= List.mapM Value.string
def text (v : Value) (key : String) := v.get key >>= Value.string
def nat (v : Value) (key : String) := v.get key >>= Value.natural

def code (v : Value) : Option Nat := do
  match ← v.string with
  | "0" => some 0
  | "1" => some 1
  | "?" => some 2
  | "!" => some 3
  | _ => none

structure Study where
  ids : List String
  rows : List Row
  field : List String
  outcome : String
  regime : String
  p : Nat
  q : Nat
  k : Nat
  whole : Bool

def project (problem : Value) : Option Study := do
  let study ← problem.get "study"
  let columns ← (← study.get "conditions").list
  let names ← columns.mapM (text · "name")
  let y ← study.get "outcome"
  let outcome ← text y "name"
  let field ← strings (← problem.get "field")
  guard ((outcome :: names).Nodup ∧ field.Nodup ∧ 0 < field.length ∧ field.length ≤ 63)
  let positions := field.map names.idxOf
  let selected ← positions.mapM (fun i => columns[i]?)
  let regimes ← (y :: selected).mapM (text · "regime")
  guard (regimes.all (["protocol","definitional","theoretical"].contains ·))
  let regime := if regimes.contains "theoretical" then "theoretical"
                else if regimes.contains "protocol" then "protocol" else "definitional"
  let cases ← (← study.get "cases").list
  let ids ← cases.mapM (text · "id")
  guard ids.Nodup
  let rows ← cases.zipIdx.mapM fun (c,i) => do
    let values ← (← (← c.get "values").list).mapM code
    guard (values.length == names.length)
    let xs ← positions.mapM (fun j => values[j]?)
    let a ← code (← c.get "outcome")
    return Row.mk i xs a
  let policy ← problem.get "policy"
  let p ← nat policy "numerator"
  let q ← nat policy "denominator"
  let k ← nat policy "min_support"
  let scope ← text problem "scope"
  guard (p ≤ q ∧ 0 < q ∧ 0 < k ∧ (scope == "all" || scope == "eligible"))
  return ⟨ids,rows,field,outcome,regime,p,q,k,scope == "all"⟩

def rowIds (s : Study) (rs : List Row) := rs.mapM fun r => s.ids[r.id]?

def exclusions (s : Study) (rs : List Row) (v : Nat) := rs.mapM fun r => do
  let names : List (String × Nat) := (s.field ++ [s.outcome]).zip (r.x ++ [r.y])
  let id ← s.ids[r.id]?
  return (id, (names.filter (fun pair : String × Nat => pair.2 == v)).map Prod.fst)

def readExclusions (doc : Value) : Option (List (String × List String)) := do
  (← doc.list).mapM fun e => do
    guard ((← e.fields).length == 2)
    return (← text e "case", ← strings (← e.get "columns"))

def key (r : Row) : String :=
  String.ofList ((signature r).map fun b => if b then '1' else '0')

def fieldValid (s : Study) (f : Value) : Option Unit := do
  let rs := s.rows
  let es := rs.filter eligible
  let status := if es.isEmpty then "empty" else
    if s.regime == "theoretical" then "theoretical" else "usable"
  guard ((← f.fields).length == 9)
  guard ((← strings (← f.get "required")) == s.field)
  guard ((← text f "regime") == s.regime && (← text f "typing") == status)
  guard ((← strings (← f.get "eligible")) == (← rowIds s es))
  guard ((← strings (← f.get "scored")) == (← rowIds s (scored rs)))
  guard ((← strings (← f.get "positives")) == (← rowIds s (positive (scored rs))))
  guard ((← readExclusions (← f.get "missing")) == (← exclusions s (es.filter (!observed ·)) 2))
  guard ((← readExclusions (← f.get "outside")) == (← exclusions s (rs.filter (!eligible ·)) 3))
  let blocks ← f.get "blocks"
  let keys := (rs.map key).eraseDups
  guard ((← blocks.fields).length == keys.length)
  for b in keys do
    guard ((← strings (← blocks.get b)) == (← rowIds s (rs.filter (key · == b))))

def rule (v : Value) : Option Rule := do
  (← strings v).mapM fun t => t.toList.mapM fun
    | '-' => some 0
    | '0' => some 1
    | '1' => some 2
    | _ => none

def covers (s : Study) (op : String) : Rule → Bool :=
  if op == "fit" then coversTable s.field.length (labels s.rows s.field.length s.p s.q s.k)
  else fun ts => (positive (scored s.rows)).all (matchesRule ts)

def candidates (s : Study) (op : String) : Rule :=
  if op == "fit" then tablePrimes s.field.length (labels s.rows s.field.length s.p s.q s.k)
  else minimal (words [0,1,2] s.field.length) (fun t => passes s.p s.q s.k (counts s.rows [t]))

def verifyCover (s : Study) (op : String) (result : Value) : Option Rule := do
  let primes ← rule (← result.get "primes")
  let answer ← rule (← result.get "cover")
  guard (primes == candidates s op)
  guard (optimal primes answer (covers s op))
  return answer

def certificate (r : Record) : Option (Study × Rule) := do
  let s ← project (← r.request.get "problem")
  guard (!s.whole || s.rows.all eligible)
  let admissible : Bool := match r.op with
    | "fit" => (table s.rows s.field.length).all (fun c => c.2 ≥ s.k)
    | "cover" => s.p == s.q && text r.result "status" == some "covered"
    | _ => false
  guard admissible
  let answer ← verifyCover s r.op r.result
  fieldValid s (← (← r.result.get "score").get "field")
  return (s,answer)

theorem cover_sound {s : Study} {op : String} {result : Value} {answer : Rule}
    (checked : verifyCover s op result = some answer) :
    answer.Sublist (candidates s op) ∧ covers s op answer = true ∧
    ∀ x, x.Sublist (candidates s op) → covers s op x = true → cheaper x answer = false := by
  simp [verifyCover,Option.bind_eq_some_iff,guard] at checked
  obtain ⟨_,_,_,_,_,_,_,_,rfl,h,rfl⟩ := checked
  exact (optimal_iff _ _ _).mp h

/-- Quantify over all input strings. Only the decoded record determines
    the field, universe of prime implicants and proposed optimum. -/
theorem certified_optimum {raw : String} {r : Record} {s : Study} {answer : Rule}
    (decoded : read raw = some r) (cert : certificate r = some (s,answer)) :
    r.request.get "op" = some (.str r.op) ∧
    (r.request.get "problem" >>= project) = some s ∧
    (r.result.get "cover" >>= rule) = some answer ∧
    answer.Sublist (candidates s r.op) ∧ covers s r.op answer = true ∧
    ∀ x, x.Sublist (candidates s r.op) → covers s r.op x = true →
      cheaper x answer = false := by
  simp [certificate,Option.bind_eq_some_iff,guard] at cert
  obtain ⟨prob,hp,study,hs,_,_,a,ha,_,_,_,_,_,h⟩ := cert
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨(paired _ _ decoded).2.1,by rw [hp]; exact hs,?_,cover_sound ha⟩
  simp [verifyCover,Option.bind_eq_some_iff,guard] at ha
  obtain ⟨_,_,_,_,val,hv,ans,hr,_,_,rfl⟩ := ha
  rw [hv]; exact hr

def validate (r : Record) (rows : List Row) (p q k : Nat) (whole : Bool) : Option Unit := do
  let v := r.result
  let problem ← (if r.op == "import_csv" then v else r.request).get "problem"
  let s ← project problem
  guard (s.rows = rows ∧ s.p = p ∧ s.q = q ∧ s.k = k ∧ s.whole = whole)
  match r.op with
  | "inspect" => fieldValid s v
  | "score" | "search" | "infer" | "import_csv" => fieldValid s (← v.get "field")
  | "audit" => fieldValid s (← (← v.get "score").get "field")
  | "extend" => fieldValid s (← (← v.get "target").get "field")
  | "design" | "history" => pure ()
  | "fit" | "cover" =>
    if r.op == "cover" && text v "status" == some "impossible" then
      guard (s.p == s.q && (!s.whole || s.rows.all eligible))
      let ps := candidates s r.op
      guard ((← rule (← v.get "primes")) == ps)
      let uncovered := (positive (scored rows)).filter (!matchesRule ps ·)
      guard (!uncovered.isEmpty)
      guard ((← strings (← v.get "uncovered")) == (← rowIds s uncovered))
      fieldValid s (← v.get "field")
    else
      let _ ← certificate r
      pure ()
  | "register" | "certify" => pure ()
  | _ => none

def check (r : Record) (rs : List Row) (p q k : Nat) (whole : Bool) :=
  (validate r rs p q k whole).isSome

theorem impossible (s : Study) (r : Row)
    (positiveRow : r ∈ positive (scored s.rows))
    (unmatched : matchesRule (candidates s "cover") r = false) :
    ∀ x, x.Sublist (candidates s "cover") → covers s "cover" x = false := by
  intro x sub
  change ((positive (scored s.rows)).all (matchesRule x)) = false
  apply Bool.eq_false_iff.mpr
  intro feasible
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp feasible r positiveRow)
  have : matchesRule (candidates s "cover") r = true :=
    List.any_eq_true.mpr ⟨t,sub.subset mem,hit⟩
  rw [unmatched] at this
  contradiction

#print axioms impossible
#print axioms Analysis.optimal_iff
#print axioms Analysis.optimal_cost
#print axioms cover_sound
#print axioms certified_optimum
end Named
