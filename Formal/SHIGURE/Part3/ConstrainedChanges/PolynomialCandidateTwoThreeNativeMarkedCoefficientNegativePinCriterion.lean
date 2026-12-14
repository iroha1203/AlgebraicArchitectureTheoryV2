import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativeOriginalComponent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackPinRejection

/-! # The localized comparison's rejection criterion at the original vertex -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateIndexedExecution

/-- The equal executions yield an identity index, as required to test a single localized pin in
Theorem 8.6. -/
private theorem sameWhole_index : sameWhole.index = 𝟙 star := rfl

/-- Disagreement at a rank-one original name rules out preservation by the
genuine coefficient pullback of the bare comparison. -/
theorem localized_rejection_of_pin_difference :
    type_of% (not_preservesNamedPins_pullback_of_component_eqToHom
      (I := Index) (P := fun _ : Index => markedSpec) (S := markedSpec.shape)
      (same := fun _ => rfl) (T := integral) (U := chartBase) (O := fun _ => Bool)
      (i := star) (D := false) (E := true)
      index chartMap read sameWhole sameWhole_index (show markedSpec.shape.Vertex from ())
      (Functor.congr_obj sameOriginalExecution selectedVertex) sameWhole_atVertex 1) :=
  not_preservesNamedPins_pullback_of_component_eqToHom
    (I := Index) (P := fun _ : Index => markedSpec) (S := markedSpec.shape)
    (same := fun _ => rfl) (T := integral) (U := chartBase) (O := fun _ => Bool)
    (i := star) (D := false) (E := true)
    index chartMap read sameWhole sameWhole_index (show markedSpec.shape.Vertex from ())
    (Functor.congr_obj sameOriginalExecution selectedVertex) sameWhole_atVertex 1

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative
