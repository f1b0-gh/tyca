import Gate

/-! Delete each object member in turn, add an unrecognised key to every
    object, delete array elements, and replace every scalar. -/
open Document

def corrupt : Nat → Value → List Value
  | 0, _ => []
  | n+1, .obj kv =>
    .obj (("unexpected",.null) :: kv) :: kv.zipIdx.flatMap fun ((k,v),i) =>
      .obj (kv.eraseIdx i) :: (corrupt n v).map fun w => .obj (kv.set i (k,w))
  | n+1, .arr xs =>
    .arr (xs ++ [.null]) :: xs.zipIdx.flatMap fun (v,i) =>
      .arr (xs.eraseIdx i) :: (corrupt n v).map fun w => .arr (xs.set i w)
  | _, .int z => [.int (z + 1)]
  | _, .bool b => [.bool (!b)]
  | _, .str s => [.str (s ++ "#")]
  | _, .null => [.str "null"]

def main (files : List String) : IO Unit := do
  let mut total := 0
  let mut ops := []
  for f in files do
    let some r := read (← IO.FS.readFile f) | throw (IO.userError f)
    unless Gate.valid r do throw (IO.userError s!"Rejected {r.op}")
    ops := r.op :: ops
    for v in corrupt 128 r.result do
      if Gate.valid {r with result := v} then
        throw (IO.userError s!"Accepted mutation of {r.op}: {repr v}")
      total := total+1
  unless operations.all ops.contains do throw (IO.userError "Incomplete set of operations")
  IO.println s!"Rejected {total} result mutations across {operations.length} operations"
