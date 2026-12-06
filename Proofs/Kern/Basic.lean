import Std

/-! Shared vocabulary of the kernel compiler: machine words, the cell memory
that the source and the PTX thread both act on, and memory events. -/
namespace Kern

abbrev U32 := BitVec 32
abbrev U64 := BitVec 64
abbrev Addr := BitVec 64

/-- Device memory as u32 cells named by their u64 byte address. Cells with
    different addresses are independent, so the model describes real memory
    only for accesses that are 4-aligned (see `BufEnv.Valid`). -/
abbrev Memory := Addr → U32

def update [DecidableEq α] (m : α → β) (key : α) (value : β) : α → β :=
  fun k => if k = key then value else m k

@[simp] theorem update_same [DecidableEq α] (m : α → β) (k : α) (v : β) :
    update m k v k = v := ite_eq_left rfl

theorem update_other [DecidableEq α] (m : α → β) (k j : α) (v : β) (h : j ≠ k) :
    update m k v j = m j := ite_eq_right h

theorem update_apply [DecidableEq α] (m : α → β) (k j : α) (v : β) :
    update m k v j = if j = k then v else m j := rfl

/-- The two operand widths of the subset, Go's `uint32` and `uint64`. -/
inductive Width | w32 | w64
  deriving DecidableEq, Repr

abbrev Width.bits : Width → Nat
  | .w32 => 32
  | .w64 => 64

abbrev Val (w : Width) := BitVec w.bits

/-- A memory access of one thread: the address of a cell it loaded or stored. -/
inductive Event
  | read (a : Addr)
  | write (a : Addr)
  deriving DecidableEq

abbrev Trace := List Event

/-- Every load of the trace is in `R` and every store is in `W`. -/
def Within (R W : Addr → Prop) (tr : Trace) : Prop :=
  ∀ e ∈ tr, match e with
    | .read a => R a
    | .write a => W a

theorem Within.nil {R W : Addr → Prop} : Within R W [] := by
  intro e he; cases he

theorem Within.read {R W : Addr → Prop} {a : Addr} (h : R a) : Within R W [.read a] := by
  intro e he; rw [List.mem_singleton.mp he]; exact h

theorem Within.write {R W : Addr → Prop} {a : Addr} (h : W a) : Within R W [.write a] := by
  intro e he; rw [List.mem_singleton.mp he]; exact h

theorem Within.append {R W : Addr → Prop} {s t : Trace}
    (hs : Within R W s) (ht : Within R W t) : Within R W (s ++ t) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hs e h
  · exact ht e h

theorem Within.of_append {R W : Addr → Prop} {s t : Trace}
    (h : Within R W (s ++ t)) : Within R W s ∧ Within R W t :=
  ⟨fun e he => h e (List.mem_append.mpr (.inl he)), fun e he => h e (List.mem_append.mpr (.inr he))⟩

theorem Within.mono {R W R' W' : Addr → Prop} {tr : Trace} (h : Within R W tr)
    (hr : ∀ a, R a → R' a) (hw : ∀ a, W a → W' a) : Within R' W' tr := by
  intro e he
  have := h e he
  cases e with
  | read a => exact hr a this
  | write a => exact hw a this

end Kern
