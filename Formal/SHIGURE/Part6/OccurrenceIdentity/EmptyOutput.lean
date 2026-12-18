import Formal.SHIGURE.Part6.OccurrenceIdentity.PrimitiveOccurrences

/-! # Empty output carrier in §17.1

The same empty graph tests consistent records and a request collapsing fixed values.
-/

namespace SHIGURE.Occurrence.EmptyOutput

/-- The total operation has one input of the fixed sort. -/
def sig : Signature where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[false], true⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Two input values, no output value. -/
def carrier : sig.SortType → Type
  | false => Bool
  | true => Empty

/-- Toggle the request for indiscriminate identification, retaining the same records. -/
def records (merge : Bool) : System (σ := sig) carrier where
  fixed := {false}
  request := fun _ _ _ => merge = true
  rows := fun _ _ => ∅
  output_domain := fun p => nomatch p

/-- Equality is a functional upper bound for the empty request. -/
theorem equality_bound :
    (records false).Extends (fun _ => ⟨Eq, eq_equivalence⟩) ∧
    (records false).Functional (fun _ => ⟨Eq, eq_equivalence⟩) :=
  ⟨fun _ _ _ h => Bool.noConfusion h, fun _ _ _ h => False.elim h⟩

/-- The two tests of Theorem 17.2 succeed, even on the empty output sort. -/
theorem consistent : (records false).Compatible (records false).closure := by
  refine ⟨fun s _ x y h => ?_, fun _ _ _ h => False.elim h⟩
  exact (records false).closure_le _ equality_bound.1 equality_bound.2 s h

/-- The fixed values detect the contrary request even without graph rows. -/
theorem conflict : ¬ (records true).Compatible (records true).closure := by
  intro h
  exact Bool.false_ne_true (h.1 false rfl false true
    ((records true).closure_extends false false true rfl))

/-- §17.1, even before testing any rows no Chapter 1 structure extends these carriers. -/
theorem no_extension : ¬ ∃ A : Structure sig, A.carrier = carrier := by
  rintro ⟨A, h⟩
  have f : Assignment carrier [false] → carrier true := h ▸
    (show Assignment A.carrier [false] → A.carrier true from A.total ())
  exact Empty.elim (f (.cons false .empty))

end SHIGURE.Occurrence.EmptyOutput
