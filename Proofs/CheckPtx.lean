import Proofs.PtxProof.Render

open PtxProof

private def reject (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

private def check (count ptx : String) (source : Option String) : IO UInt32 := do
  let some n := count.toNat? | return ← reject "N must be a decimal integer in 1..32"
  if n < 1 || 32 < n then
    return ← reject "N must be a decimal integer in 1..32"
  let ptxBytes ← IO.FS.readBinFile ptx
  -- Preserve the PTX-only path and report a PTX mismatch before opening GOFILE.
  if !matchesPtx n ptxBytes then
    return ← reject s!"{ptx}: not the canonical PTX for N={n}"
  if let some path := source then
    if !matchesPair n ptxBytes (← IO.FS.readBinFile path) then
      return ← reject s!"{path}: not the canonical Go source for N={n}"
  return 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [count, ptx] => check count ptx none
    | [count, ptx, source] => check count ptx (some source)
    | _ => reject "usage: checkptx N FILE [GOFILE]"
  catch err =>
    reject s!"checkptx: {err}"
