import Reports

namespace ImportCsv
open Document Named Reports

inductive State where
  | start | raw | quoted | closed | cr
  deriving BEq

/-- CRLF, LF, and quoted fields with doubled quotes. Inside quotes even a
    line break is data. Outside them a bare CR is an error. -/
def parse (input : String) : Option (List (List String)) := do
  let mut state := State.start
  let mut rows := []
  let mut row := []
  let mut cell := []
  let cs := input.toList
  for c in (if cs.head? == some (Char.ofNat 65279) then cs.tail else cs) do
    if state == .cr then
      guard (c == '\n')
      state := .start
    else if state == .quoted then
      if c == '"' then state := .closed else cell := c :: cell
    else if c == '"' then
      guard (state == .closed || state == .start)
      if state == .closed then cell := c :: cell
      state := .quoted
    else if c == ',' || c == '\n' || c == '\r' then
      row := String.ofList cell.reverse :: row
      cell := []
      if c != ',' then
        rows := row.reverse :: rows
        row := []
      state := if c == '\r' then .cr else .start
    else
      guard (state != .closed)
      cell := c :: cell
      state := .raw
  guard (state != .quoted && state != .cr)
  if state != .start || !row.isEmpty then rows := (String.ofList cell.reverse :: row).reverse :: rows
  return rows.reverse

def column (v : Value) : Option (String × String × String) := do
  keys v ["name","regime","source"]
  return (← text v "name",← text v "regime",← text v "source")

def check (q v : Value) : Option Unit := do
  keys v ["problem","field"]
  let a ← q.get "schema"
  keys a ["version","id","conditions","outcome","field","scope","policy"]
  let b ← v.get "problem"
  let study ← b.get "study"
  guard ((← text a "version") == (← text study "version") && (← text a "scope") == (← text b "scope"))
  guard ((← texts a "field") == (← texts b "field") && (← Bindings.policy a) == (← Bindings.policy b))
  keys (← a.get "policy") ["numerator","denominator","min_support"]
  let cols ← (← array a "conditions").mapM column
  let y ← column (← a.get "outcome")
  guard (cols == (← (← array study "conditions").mapM column) && y == (← column (← study.get "outcome")))
  let id ← text a "id"
  let header := id :: (cols.map Prod.fst ++ [y.1])
  guard (header.Nodup ∧ nonblank id)
  let cases ← array study "cases"
  guard (!cases.isEmpty)
  let data ← cases.mapM fun c => do return (← text c "id") :: ((← texts c "values") ++ [← text c "outcome"])
  guard ((← parse (← text q "csv")) == header :: data)

end ImportCsv
