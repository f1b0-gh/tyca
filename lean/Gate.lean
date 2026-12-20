import Schema
import Nominal
import Research
import Release
import Warranted

/-! A successful public answer must be bound to the caller's own document.
    The producer does not supply a separate numerical interpretation. -/
namespace Gate
open Document Analysis Named Reports

def binary (r : Record) (s : Study) : Option Unit := do
  let v := r.result
  let q := r.request
  if ["search","fit","cover"].contains r.op then
    Work.binary r s
    Bindings.binary r s
  match r.op with
  | "inspect" => fieldValid s v
  | "import_csv" =>
    ImportCsv.check q v
    fieldValid s (← v.get "field")
  | "search" =>
    keys v ["field","terms"]
    fieldValid s (← v.get "field")
    for item in ← array v "terms" do keys item ["term","consistency"]
  | "fit" =>
    keys v ["cells","labels","primes","cover","score"]
    keys (← v.get "score") ["field","matched","successful","consistency","coverage","passes"]
  | "cover" =>
    if text v "status" == some "impossible" then
      keys v ["status","primes","uncovered","field"]
      Named.validate r s.rows s.p s.q s.k s.whole
    else
      keys v ["status","primes","cover","score"]
      keys (← v.get "score") ["field","matched","successful","consistency","coverage","passes"]
  | "register" => Reports.register s q v
  | "certify" => Reports.certify s (← single (← q.get "term")) v
  | _ =>
    let t ← rule (← q.get "rule")
    guard (t.all fun a => a.length == s.field.length)
    match r.op with
    | "score" => Reports.score s t v
    | "audit" => Diagnostics.audit s t q v
    | "infer" =>
      Work.allowed q (Work.infer s t)
      Reports.inference s t v
    | "extend" => extension s t q v
    | "design" =>
      Work.plan q s t
      Research.design s t v
    | "history" => Research.history s t q v
    | _ => none

def validate (r : Record) : Option Unit := do
  Schema.request r
  match r.op with
  | "refit" => Schema.release r; Release.check r
  | "mv" | "mv_search" | "recode" => Nominal.check r
  | "fuzzy" | "fuzzy_search" => Calibrated.fuzzy r
  | _ =>
    let p ← (if r.op == "import_csv" then r.result else r.request).get "problem"
    binary r (← Named.project p)

def needsCover (r : Record) : Bool :=
  r.op == "fit" || (r.op == "cover" && text r.result "status" != some "impossible")

def valid (r : Record) : Bool :=
  (validate r).isSome && (r.op != "infer" || Bindings.check r) &&
    (!needsCover r || (certificate r).isSome)

def echoed (a : String) := (read a).map Record.request
def check (a : String) := (read a).any valid

def Accepted (q a : String) : Prop := decode q = echoed a ∧ check a = true

theorem bound {q a : String} (h : Accepted q a) :
    ∃ r, read a = some r ∧ decode q = some r.request ∧ valid r = true := by
  unfold Accepted echoed check at h
  cases ha : read a with
  | none => simp [ha] at h
  | some r =>
    simp [ha] at h
    exact ⟨r,rfl,h⟩

theorem inference {q a : String} (h : Accepted q a)
    (op : (decode q >>= (·.get "op")) = some (.str "infer")) :
    ∃ r s t name, read a = some r ∧ decode q = some r.request ∧
      (r.request.get "problem" >>= Named.project) = some s ∧
      (r.request.get "rule" >>= rule) = some t ∧
      (r.result.get "decision" >>= Bindings.conclusion) = some name ∧
      if s.whole && !s.rows.all eligible then name = "inapplicable"
      else Bindings.Warranted (s.rows.filter eligible) t s.p s.q s.k name := by
  obtain ⟨r,ha,hq,hv⟩ := bound h
  have tag : r.op = "infer" := by simpa [hq,(paired _ _ ha).2.1] using op
  have ok : Bindings.check r = true := by
    simp [valid,tag] at hv
    exact hv.1.2
  obtain ⟨s,t,name,hs⟩ := Bindings.document_warrant ha tag ok
  exact ⟨r,s,t,name,ha,hq,hs⟩

theorem optimum {q a : String} {r : Record} (h : Accepted q a)
    (ha : read a = some r) (op : needsCover r = true) :
    ∃ s answer, (decode q >>= (·.get "problem") >>= Named.project) = some s ∧
      (r.result.get "cover" >>= rule) = some answer ∧
      answer.Sublist (candidates s r.op) ∧ covers s r.op answer = true ∧
      ∀ x, x.Sublist (candidates s r.op) → covers s r.op x = true → cheaper x answer = false := by
  obtain ⟨z,hz,hq,hv⟩ := bound h
  have := read_unique _ _ _ hz ha
  subst z
  simp [valid,op,Option.isSome_iff_exists] at hv
  obtain ⟨s,answer,cert⟩ := hv.2
  obtain ⟨_,hs,rest⟩ := certified_optimum ha cert
  exact ⟨s,answer,by rw [hq]; exact hs,rest⟩

#print axioms bound
#print axioms inference
#print axioms optimum
end Gate
