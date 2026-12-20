import Lean
import Gate

/-! No caller-supplied syntax. The two strings become literal arguments of
    one proposition. Only an accepted declaration permits publication. -/
open Lean
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536

private def inputString (key : String) : IO String := do
  let some path ← IO.getEnv key | throw (IO.userError "missing input path")
  let bytes ← IO.FS.readBinFile path
  let some s := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  unless s.toUTF8 == bytes do throw (IO.userError "UTF-8 round trip failed")
  return s

run_cmd do
  let q ← inputString "TYCA_REQUEST"
  let a ← inputString "TYCA_RECORD"
  unless Document.decode q == Gate.echoed a && Gate.check a do
    throwError "the report failed independent validation against the original request"
  Elab.Command.liftTermElabM do
    let type := mkApp2 (mkConst ``Gate.Accepted) (mkStrLit q) (mkStrLit a)
    let rhs := mkApp (mkConst ``Gate.echoed) (mkStrLit a)
    let yes := mkConst ``Bool.true
    let value := mkApp4 (mkConst ``And.intro) (← Meta.mkEq rhs rhs) (← Meta.mkEq yes yes)
      (← Meta.mkEqRefl rhs) (← Meta.mkEqRefl yes)
    addDecl (.thmDecl {name := `accepted, levelParams := [], type, value})
  let some path ← IO.getEnv "TYCA_VALIDATED" | throwError "missing destination"
  IO.FS.writeBinFile path a.toUTF8

#print axioms accepted
