import Proofs.PtxProof.Compile
import Proofs.Kern.Compile
import Proofs.Kern.UserCompile

private def reject (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

private def emit (output : ByteArray) : IO UInt32 := do
  let stdout ← IO.getStdout
  stdout.write output
  stdout.flush
  return 0

private def run (path : String) (widthOnly : Bool) : IO UInt32 := do
  let source ← IO.FS.readBinFile path
  let result := if widthOnly then
      (PtxProof.recognizeGo source).map (fun n => s!"{n}\n".toUTF8)
    else PtxProof.compileGo source
  let some output := result
    | return ← reject s!"{path}: not a canonical Go source for N in 1..32"
  emit output

/-- Keep the exact source contracts for reserved names. Read a user kernel otherwise. -/
private def runKernel (name path : String) : IO UInt32 := do
  if name == "Add" then return ← run path false
  let source ← IO.FS.readBinFile path
  if (Kern.lookup name).isNone then
    match Kern.User.compile name source with
    | .error msg => return ← reject s!"{path}: {name}: {msg}"
    | .ok output => return ← emit output
  let some output := Kern.compileKern name source
    | return ← reject s!"{path}: not a canonical Go source for kernel {name}"
  emit output

/-- Print the canonical Go source of a registered kernel. -/
private def canonical (name : String) : IO UInt32 := do
  let some k := Kern.lookup name | return ← reject s!"gompile-verified: unknown kernel {name}"
  emit (Kern.canonicalGo k)

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [path] => run path false
    | ["-width", path] => run path true
    | ["-func", name, path] => runKernel name path
    | ["-canonical", name] => canonical name
    | _ => reject "usage: gompile-verified [-width] SOURCE.go\n       gompile-verified -func NAME SOURCE.go\n       gompile-verified -canonical NAME"
  catch err =>
    reject s!"gompile-verified: {err}"
