import ImportCsv

namespace Schema
open Document Named Bindings Reports

def object (v : Value) (required optional : List String) : Option Unit := do
  let ks := (← v.fields).map Prod.fst
  guard (required.all ks.contains && ks.all (required ++ optional).contains)

def policyValid (prob : Value) : Option Unit := do
  keys (← prob.get "policy") ["numerator","denominator","min_support"]
  let (p,q,k) ← policy prob
  guard (p ≤ q ∧ 0 < q ∧ q < 2^32 ∧ 0 < k ∧ k < 2^64)

def study (prob : Value) (multi fuzzy : Bool) : Option Unit := do
  let data ← if multi || fuzzy then some prob else prob.get "study"
  if multi then keys prob ["version","conditions","outcome","cases","policy","scope"]
  else if fuzzy then keys prob ["version","conditions","outcome","cases","policy"]
  else
    keys prob ["study","field","scope","policy"]
    keys data ["version","conditions","outcome","cases"]
  policyValid prob
  if !fuzzy then guard (["all","eligible"].contains (← text prob "scope"))
  guard (nonblank (← text data "version"))
  let cols ← array data "conditions"
  if multi || fuzzy then guard (0 < cols.length ∧ cols.length ≤ 63)
  let declarations ← cols.mapM fun c => do
    if !multi then return c
    keys c ["column","levels"]
    c.get "column"
  let names ← ((← data.get "outcome") :: declarations).mapM fun c => do
    let (name,regime,source) ← ImportCsv.column c
    guard (nonblank name && nonblank source && ["protocol","theoretical","definitional"].contains regime)
    return name
  guard names.Nodup
  let cases ← array data "cases"
  guard (cases.length < 2^32)
  let ids ← cases.mapM fun c => do
    keys c (["id","values","outcome"] ++ if fuzzy then ["weight"] else [])
    if multi then
      for cell in ← array c "values" do object cell [] ["raw","defined","compatible"]
    text c "id"
  guard (ids.Nodup ∧ ids.all nonblank)

def events (q : Value) : Option Unit := do
  for e in ← array q "events" do
    keys e ["id","operation"]
    guard (nonblank (← text e "id"))
    let op ← e.get "operation"
    match ← text op "kind" with
    | "observe" => keys op ["kind","measurement","value"]
    | "announce" => keys op ["kind","claim"]
    | "explain" => keys op ["kind"]
    | "correct" => keys op ["kind","previous","value"]
    | "withdraw" => keys op ["kind","previous"]
    | _ => none

def request (r : Record) : Option Unit := do
  let q := r.request
  let extra ← match r.op with
    | "refit" => some ["release"]
    | "import_csv" => some ["schema","csv"]
    | "inspect" => some ["problem"]
    | "score" | "fuzzy" => some ["problem","rule"]
    | "search" | "cover" | "fit" | "mv_search" | "fuzzy_search" => some ["problem","budget"]
    | "infer" | "design" => some ["problem","rule","budget"]
    | "extend" => some ["problem","rule","source","budget"]
    | "certify" => some ["problem","term"]
    | "mv" => some ["problem","term","budget"]
    | "recode" => some ["problem","predicates","budget"]
    | "audit" => some ["problem","rule","declaration"]
    | "register" => some ["problem","groups","rules","budget"]
    | "history" => some ["problem","rule","events","budget"]
    | _ => none
  keys q ("op" :: extra)
  if extra.contains "budget" then Work.allowed q 0
  if r.op == "refit" then return ()
  if r.op == "history" then events q
  if r.op == "audit" then
    object (← q.get "declaration") ["column"] ["predicate","derived","add_back"]
  if r.op == "register" then
    for g in ← array q "groups" do
      keys g ["cases","name"]
      guard (nonblank (← text g "name"))
  let prob ← (if r.op == "import_csv" then r.result else q).get "problem"
  study prob (["mv","mv_search","recode"].contains r.op) (["fuzzy","fuzzy_search"].contains r.op)

def release (r : Record) : Option Unit := do
  let a ← r.request.get "release"
  object a ["version","conditions","outcome","policy","sizes","target","edges"] ["source"]
  policyValid a
  let cols ← texts a "conditions"
  let names := (← text a "outcome") :: cols
  guard (!cols.isEmpty && cols.length < 64 && names.all nonblank && decide names.Nodup && nonblank (← text a "version"))
  for key in ["sizes","edges"] do
    let ns ← (← array a key).mapM Value.natural
    guard (ns.all (fun x => decide (x < 2^64)))
    if key == "sizes" then guard (ns.length == 2^cols.length)
  if let some src ← nullable Value.list ((a.get "source").getD .null) then
    for entry in src do keys entry ["hits","support"]
  let v := r.result
  keys v ["verdict","feasible","target","base","first","supporting","opposing","blocks","ask_at_least","identify_queries"]
  for key in ["first","supporting","opposing"] do
    let w ← v.get key
    if !nullValue w then keys w ["z","hits","labels"]
  for key in ["target","feasible"] do keys (← v.get key) ["lo","hi"]
  for b in ← array v "blocks" do
    keys b ["range","flip"]
    keys (← b.get "range") ["lo","hi"]

end Schema
