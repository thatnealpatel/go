import Proofs.PtxProof.Compile

private def reject (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

private def run (path : String) (widthOnly : Bool) : IO UInt32 := do
  let source ← IO.FS.readBinFile path
  let result := if widthOnly then
      (PtxProof.recognizeGo source).map (fun n => s!"{n}\n".toUTF8)
    else PtxProof.compileGo source
  let some output := result
    | return ← reject s!"{path}: not a canonical Go source for N in 1..32"
  let stdout ← IO.getStdout
  stdout.write output
  stdout.flush
  return 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [path] => run path false
    | ["-width", path] => run path true
    | _ => reject "usage: gompile-verified [-width] SOURCE.go"
  catch err =>
    reject s!"gompile-verified: {err}"
