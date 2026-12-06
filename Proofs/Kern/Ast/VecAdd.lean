import Proofs.Kern.Source

/-! Syntax tree of the example kernel `VecAdd`: thread `tx` of row 0 stores
`x[tx] + y[tx]` to `z[tx]` when `tx < n`. It has no checked-in Go file;
`gompile-verified -canonical VecAdd` prints its source. -/
namespace Kern.Ast.VecAdd

-- buffers
abbrev «z» : Nat := 0
abbrev «x» : Nat := 1
abbrev «y» : Nat := 2

-- u32 variables
abbrev «tx» : Nat := 0
abbrev «ty» : Nat := 1
abbrev «n» : Nat := 2
abbrev «a» : Nat := 3
abbrev «b» : Nat := 4

def body : Stmt :=
  .decl .w32 «a» 0 ;;
  .decl .w32 «b» 0 ;;
  .ifThen .w32 .eq (.var «ty») (.lit 0) (
    .ifThen .w32 .lt (.var «tx») (.var «n») (
      .load «a» «x» (.var «tx») ;;
      .load «b» «y» (.var «tx») ;;
      .bin .w32 «a» .add (.var «a») (.var «b») ;;
      .store «z» (.var «tx») (.var «a»)
    )
  )

def kernel : Kernel where
  name := "VecAdd"
  bufs := ["z", "x", "y"]
  scalars := ["n"]
  locals32 := ["a", "b"]
  locals64 := []
  body := body

end Kern.Ast.VecAdd
