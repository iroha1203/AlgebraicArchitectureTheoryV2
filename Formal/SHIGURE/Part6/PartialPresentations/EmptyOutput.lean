import Formal.SHIGURE.Part6.PartialPresentations.FiniteCompletion

/-! # No output candidate at a required input (Theorem 18.3)

A nullary total operation already requires a value, even when nothing
was recorded and the carrier of its output sort is empty.
-/

namespace SHIGURE.Observation.EmptyOutput

/-- The input product has just the empty assignment. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Unit
  Partial := Empty
  Rel := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[], ()⟩
  partialArity := Empty.elim
  relInputs := Empty.elim
  quantityArity := Empty.elim

/-- There are no possible values for the required output. -/
abbrev frame : Frame sig := ⟨fun _ => Empty, ∅, Empty, Empty.elim⟩

/-- Neither the background nor any record restricts a candidate. -/
def blank : Presentation frame := ⟨Set.univ, ∅⟩

/-- Even this blank presentation fails because of totality. -/
theorem inconsistent : ¬ blank.Comp.Nonempty :=
  empty_output blank () .empty inferInstance

/-- An empty table suffices to enumerate an empty type. -/
private def empty : Enumeration Empty := ⟨[], fun x => nomatch x⟩

/-- All input data for the finite test, without a default output. -/
def data : frame.FiniteData where
  carrier := fun _ => empty
  carrierEq := fun _ => inferInstance
  total := ⟨[()], fun _ => by simp⟩
  totalEq := inferInstance
  partialOp := empty
  partialOpEq := inferInstance
  relation := empty
  relationEq := inferInstance
  quantity := empty
  quantityEq := inferInstance
  slot := empty
  slotEq := inferInstance
  value := fun x => nomatch x

/-- The enumeration actually returns an empty list before the record tests. -/
theorem no_tables : data.worlds.values = [] := by
  cases h : data.worlds.values with
  | nil => rfl
  | cons w _ => exact Empty.elim (w.total () .empty)

end SHIGURE.Observation.EmptyOutput
