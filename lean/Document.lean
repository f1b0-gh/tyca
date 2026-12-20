import Std

/-! Total JSON decoding for TYCA documents. The numerical types on the wire
    are integers. Decimal memberships and case identifiers are strings.
    No coercion between a boolean, a number and a string is permitted. -/
namespace Document

inductive Value where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (xs : List Value)
  | obj (pairs : List (String × Value))
  deriving BEq, Repr, Inhabited

abbrev Input := List Char
abbrev Reader (α : Type) := Input → Option (α × Input)

def spaces (cs : Input) : Input :=
  cs.dropWhile fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def hex : Reader Nat
  | a::b::c::d::cs => do
    let x ← nibble a
    let y ← nibble b
    let z ← nibble c
    let w ← nibble d
    return (4096*x + 256*y + 16*z + w,cs)
  | _ => none

private def escaped : Reader Char
  | 'u'::cs => do
    let (hi,rest) ← hex cs
    if 0xd800 ≤ hi && hi < 0xdc00 then
      let '\\'::'u'::tail := rest | none
      let (lo,left) ← hex tail
      guard (0xdc00 ≤ lo && lo < 0xe000)
      return (Char.ofNat (0x10000 + (hi - 0xd800)*1024 + (lo - 0xdc00)),left)
    guard (hi < 0xd800 || 0xe000 ≤ hi)
    return (Char.ofNat hi,rest)
  | c::cs => do
    let v ← match c with
      | '"' | '\\' | '/' => some c
      | 'b' => some (Char.ofNat 8)
      | 'f' => some (Char.ofNat 12)
      | 'n' => some '\n'
      | 'r' => some '\r'
      | 't' => some '\t'
      | _ => none
    return (v,cs)
  | [] => none

private def chars : Nat → Input → Reader String
  | 0, _, _ => none
  | _+1, acc, '"'::cs => some (String.ofList acc.reverse,cs)
  | fuel+1, acc, '\\'::cs => do
    let (v,rest) ← escaped cs
    chars fuel (v::acc) rest
  | fuel+1, acc, c::cs =>
    if c.toNat < 32 then none else chars fuel (c::acc) cs
  | _+1, _, [] => none

private def quoted (fuel : Nat) : Reader String
  | '"'::cs => chars fuel [] cs
  | _ => none

private def digits (acc : Nat) : Input → Nat × Input
  | [] => (acc,[])
  | c::cs =>
    if c.isDigit then digits (10*acc + (c.toNat - 48)) cs else (acc,c::cs)

private def unsigned : Reader Nat
  | '0'::cs => some (0,cs)
  | c::cs => if c.isDigit then some (digits (c.toNat-48) cs) else none
  | [] => none

private def integer : Reader Value
  | '-'::cs => do
    let (n,rest) ← unsigned cs
    guard (0 < n && n ≤ 2^127)
    return (.int (-(n : Int)),rest)
  | cs => do
    let (n,rest) ← unsigned cs
    guard (n < 2^128)
    return (.int n,rest)

private def items {α : Type} (read : Reader α) (close : Char) :
    Nat → List α → Reader (List α)
  | 0, _, _ => none
  | fuel+1, acc, cs => do
    let (x,rest) ← read (spaces cs)
    let c::tail := spaces rest | none
    if c == close then return ((x::acc).reverse,tail)
    guard (c == ',')
    items read close fuel (x::acc) tail

private def member (read : Reader Value) (fuel : Nat) : Reader (String × Value) :=
  fun cs => do
    let (key,rest) ← quoted fuel cs
    let ':'::tail := spaces rest | none
    let (value,left) ← read (spaces tail)
    return ((key,value),left)

/-- Object order is immaterial. Two spellings of the same key collide after
    decoding, even if a Unicode escape appears in just one spelling. -/
private def parse (fuel : Nat) : Nat → Reader Value
  | 0, _ => none
  | depth+1, cs => do
    match cs with
    | 'n'::'u'::'l'::'l'::rest => return (.null,rest)
    | 't'::'r'::'u'::'e'::rest => return (.bool true,rest)
    | 'f'::'a'::'l'::'s'::'e'::rest => return (.bool false,rest)
    | '"'::_ =>
      let (s,rest) ← quoted fuel cs
      return (.str s,rest)
    | '['::tail =>
      match spaces tail with
      | ']'::rest => return (.arr [],rest)
      | xs =>
        let (vs,rest) ← items (parse fuel depth) ']' fuel [] xs
        return (.arr vs,rest)
    | '{'::tail =>
      match spaces tail with
      | '}'::rest => return (.obj [],rest)
      | xs =>
        let (pairs,rest) ← items (member (parse fuel depth) fuel) '}' fuel [] xs
        guard (pairs.map Prod.fst).Nodup
        return (.obj pairs,rest)
    | _ => integer cs

def decode (text : String) : Option Value := do
  let (value,rest) ← parse text.length 128 (spaces text.toList)
  guard (spaces rest).isEmpty
  return value

def Value.fields : Value → Option (List (String × Value))
  | .obj pairs => some pairs
  | _ => none

def Value.get (value : Value) (key : String) : Option Value := do
  let pairs ← value.fields
  pairs.lookup key

def Value.string : Value → Option String
  | .str text => some text
  | _ => none

def Value.list : Value → Option (List Value)
  | .arr xs => some xs
  | _ => none

def Value.number : Value → Option Int
  | .int x => some x
  | _ => none

def Value.natural (v : Value) : Option Nat := do
  let n ← v.number
  guard (n ≥ 0)
  return n.toNat

def operations := ["import_csv","inspect","score","search","cover","fit","audit",
  "infer","refit","certify","extend","register","design","history",
  "mv","mv_search","recode","fuzzy","fuzzy_search"]

structure Record where
  op : String
  request : Value
  result : Value
  deriving BEq, Repr

def envelope (record : Value) : Option Record := do
  let root ← record.fields
  guard (root.length == 2)
  let request ← record.get "request"
  let report ← record.get "report"
  let fields ← report.fields
  guard (fields.length == 2)
  let op ← (← request.get "op").string
  guard (operations.contains op)
  let tag ← (← report.get "op").string
  guard (tag == op)
  let result ← report.get "result"
  return ⟨op,request,result⟩

def read (text : String) := (decode text).bind envelope

theorem read_unique (s : String) (x y : Record) (a : read s = some x) (b : read s = some y) :
    x = y := by rw [a] at b; exact Option.some.inj b

theorem paired (s : String) (r : Record) (h : read s = some r) :
    r.op ∈ operations ∧ r.request.get "op" = some (.str r.op) ∧
    ∃ doc report, decode s = some doc ∧ doc.get "request" = some r.request ∧
      doc.get "report" = some report ∧ report.get "op" = some (.str r.op) ∧
      report.get "result" = some r.result := by
  simp [read,envelope,Option.bind_eq_some_iff,guard] at h
  obtain ⟨doc,d,_,_,_,req,q,rep,p,_,_,_,o,ho,name,hn,valid,t,ht,tag,hs,e,result,hr,rfl⟩ := h
  have inv (v : Value) (x : String) (h : v.string = some x) : v = .str x := by
    cases v <;> simp [Value.string] at h <;> simp [h]
  subst tag
  exact ⟨valid,ho.trans (congrArg some (inv _ _ hn)),doc,rep,d,q,p,
    ht.trans (congrArg some (inv _ _ hs)),hr⟩

-- Cross-implementation regressions at the raw text boundary.
example : decode "{\"op\":1,\"o\\u0070\":2}" = none := by rfl
example : decode "[1,]" = none := by rfl
example : decode "true false" = none := by rfl
example : decode "[01]" = none := by rfl
example : decode "\"\\ud800\"" = none := by rfl
example : decode "\"\\ud83c\\udf31\"" = some (.str "🌱") := by rfl
example : read "{\"request\":{\"op\":\"fit\"},\"report\":{\"op\":\"cover\",\"result\":null}}" =
    none := by rfl

#print axioms paired
end Document
