import Proofs.Kern.UserParse

namespace Kern.User

private def source (name params : String) (body : List String) : String :=
  "\n".intercalate (["package kernels", "", s!"func {name}(tx, ty uint32{params}) " ++ "{"] ++
    body ++ ["}", ""])

private def transpose : String := source "Transpose" ", dst, src []uint32, width, height uint32" [
  "\tin := uint32(0)",
  "\tout := uint32(0)",
  "\tvalue := uint32(0)",
  "\tif ty < height {",
  "\t\tif tx < width {",
  "\t\t\tin = ty * width",
  "\t\t\tin = in + tx",
  "\t\t\tout = tx * height",
  "\t\t\tout = out + ty",
  "\t\t\tvalue = src[in]",
  "\t\t\tdst[out] = value",
  "\t\t}",
  "\t}"]

private def expectKernel (name text : String) : IO Kernel := do
  match parse name text with
  | .ok k =>
    unless k.wf && k.name == name && k.go.toUTF8.data == text.toUTF8.data do
      throw (IO.userError s!"invalid tree for {name}")
    return k
  | .error e => throw (IO.userError s!"expected to parse {name}: {e}")

#eval do
  for text in [transpose, transpose.replace "in + tx" "in ^ tx",
      transpose.replace "dst[out] = value" "value = value + 7\n\t\t\tdst[out] = value"] do
    let k ← expectKernel "Transpose" text
    unless k.bufs == ["dst", "src"] && k.scalars == ["width", "height"] &&
        k.locals32 == ["in", "out", "value"] && k.locals64.isEmpty do
      throw (IO.userError "wrong Transpose bindings")
  discard <| expectKernel "Empty" (source "Empty" "" [])
  discard <| expectKernel "K" (source "K" ", b []uint32" [
    "\tv := uint32(4294967295)", "\tif 4294967295 != tx {", "\t\tv = v << 31", "\t} else {",
    "\t\tv = v >> 0", "\t}", "\tb[2147483647] = v"])

#eval show IO Unit from do
  let kernel := source "K" ", b []uint32"
  let cases : List (String × String × String) := [
      ("wrong function name", "Wrong", transpose),
      ("blank parameter", "K", source "K" ", _ []uint32" []),
      ("duplicate parameter", "K", source "K" ", b []uint32, b uint32" []),
      ("function shadows type", "uint32", source "uint32" "" []),
      ("init signature", "init", source "init" "" []),
      ("shadowed scalar", "K", kernel ["\ttx := uint32(0)", "\tb[0] = tx"]),
      ("nested shadowing", "K", kernel ["\tv := uint32(0)", "\tif ty < tx {",
        "\t\tv := uint32(1)", "\t}", "\tb[0] = v"]),
      ("use before declaration", "K", kernel ["\tb[0] = v", "\tv := uint32(0)"]),
      ("assignment is not use", "K", kernel ["\tv := uint32(0)", "\tv = tx"]),
      ("literal overflow", "K", kernel ["\tb[0] = 4294967296"]),
      ("octal literal", "K", kernel ["\tb[0] = 010"]),
      ("literal index overflow", "K", kernel ["\tb[2147483648] = tx"]),
      ("untyped subtraction", "K", kernel ["\tv := uint32(0)", "\tv = 0 - 1", "\tb[0] = v"]),
      ("literal shift left operand", "K", kernel ["\tv := uint32(0)", "\tv = 1 << 1", "\tb[0] = v"]),
      ("variable shift count", "K", kernel ["\tv := uint32(0)", "\tv = tx << ty", "\tb[0] = v"]),
      ("oversized shift count", "K", kernel ["\tv := uint32(0)", "\tv = tx << 32", "\tb[0] = v"])]
  for (caseName, name, text) in cases do
    if let .ok _ := parse name text then throw (IO.userError s!"unexpectedly accepted: {caseName}")

end Kern.User
