import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientVertexComposition

/-! # Two-point tests of vertex transport in Theorem 8.6

## Implementation notes

With the identity functor and fixed endpoints, changing just one arrow
distinguishes a commuting comparison from an arbitrary parallel pair.
-/

open CategoryTheory

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

/-- The two identity arrows agree after transport, whereas reversing the direct
arrow changes the image of the first point of the same two-point set. -/
theorem coefficient_transport_identity_and_flip :
    CoefficientComparisonTransport rfl rfl (𝟙 Bool) (𝟙 Bool) ∧
      ¬ CoefficientComparisonTransport rfl rfl (𝟙 Bool) (fun b => Bool.not b) := by
  refine ⟨rfl, fun h => ?_⟩
  have e : false = true := congrArg (fun f : Bool ⟶ Bool => f false) h
  exact Bool.noConfusion e

/-- After mapping and conjugating the identity square, flipping only its right
edge violates the comparison at the first point. -/
theorem mapped_square_identity_and_flip :
    MappedConjugateFormula (𝟭 (Type)) (Iso.refl Bool) (Iso.refl Bool)
      (Iso.refl Bool) (Iso.refl Bool) (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) ∧
    ¬ MappedConjugateFormula (𝟭 (Type)) (Iso.refl Bool) (Iso.refl Bool)
      (Iso.refl Bool) (Iso.refl Bool) (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) (fun b => Bool.not b) := by
  refine ⟨rfl, fun h => ?_⟩
  have e : true = false := congrArg (fun f : Bool ⟶ Bool => f false) h
  exact Bool.noConfusion e

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
