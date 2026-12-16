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

/-- Retaining the quantity in the covered context ensures an actual local reader. -/
theorem retained_reader [Nontrivial A]
    (h : Declaration.quantity PUnit.unit ∈ U.declarations) :
    ∃ i g, (joint A).RespectsRestriction (positions A (cover.piece i)) g :=
  (reader_iff A cover).mpr (together_inputs_of_quantity cover h)

end SHIGURE.SumObservation
