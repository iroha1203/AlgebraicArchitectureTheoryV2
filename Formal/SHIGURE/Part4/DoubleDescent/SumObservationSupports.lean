import Formal.SHIGURE.Part4.DoubleDescent.SumObservationCover
import Formal.SHIGURE.Part4.DoubleDescent.SumObservationRestriction

/-! # Joint support and actual restriction of the sum observation in Example 10.9

## Implementation notes

Select positions by their sort declarations. The resulting test is
the restriction criterion for the named quantity itself. This
compares the two separate state contexts even though neither of them
contains the declaration of the quantity.
-/

namespace SHIGURE.SumObservation
universe u
variable (A : Type u) [AddGroup A]

/-- Input positions available in the given declaration context. -/
def positions (V : DeclarationContext presentation.{u}) : Set (joint A).product.Index :=
  {i | Declaration.sort ((joint A).product.sort i) ∈ V.declarations}

variable {U : DeclarationContext presentation.{u}} (cover : DeclarationCover U)

/-- Joint support is equivalent to the existence of a certified restriction
of the sum to the input variables of one patch. -/
theorem reader_iff [Nontrivial A] :
    (∃ i g, (joint A).RespectsRestriction (positions A (cover.piece i)) g) ↔
      SupportCover.Together cover (fun _ : Unit => inputSupport) := by
  rw [together_inputs_iff]
  exact exists_congr fun i => can_read_iff (A := A) (positions A (cover.piece i))

/-- No choice of a reader on either separate input recovers the original observation. -/
theorem no_split_reader [Nontrivial A] :
    ¬ ∃ i g, (joint A).RespectsRestriction (positions A (splitCover.piece i)) g :=
  fun h => not_together_split ((reader_iff A splitCover).mp h)

/-- On every patch containing the quantity, the observation itself restricts. -/
theorem read_on_piece (i : cover.Index)
    (h : Declaration.quantity PUnit.unit ∈ (cover.piece i).declarations) :
    ∃ g, (joint A).RespectsRestriction (positions A (cover.piece i)) g :=
  can_read _ (sorts_of_quantity h).1 (sorts_of_quantity h).2.1

/-- One patch retains the named quantity and its actual reader, for any group. -/
theorem retained_reader (h : Declaration.quantity PUnit.unit ∈ U.declarations) :
    ∃ i, Declaration.quantity PUnit.unit ∈ (cover.piece i).declarations ∧
      ∃ g, (joint A).RespectsRestriction (positions A (cover.piece i)) g := by
  obtain ⟨i, hi⟩ := cover.covers h
  exact ⟨i, hi, read_on_piece A cover i hi⟩

end SHIGURE.SumObservation
