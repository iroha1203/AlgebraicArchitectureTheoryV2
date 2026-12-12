import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathUnitSimplex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedPathAction

/-! # Reindexing the rooted coefficient unit

## Implementation notes

Use the type of the general comparison at the original functors.
Expanding the fixed categories here would repeat the verification of
the lifted path maps already made in the general proof.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K) (S : Over X)

/-- Theorem 7.7. Reindexing preserves the actual unit of the
coefficient action on primitive polynomial paths. -/
theorem rootedPrimitiveUnit_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (pathUnit_simplex (primitiveArrowEquiv D U (rootedData data S))
      (rootedCoefficientTotal data D U (𝟙 S)) (rootedCoefficientTotalUnit data D U S) θ) :=
  pathUnit_simplex (primitiveArrowEquiv D U (rootedData data S))
    (rootedCoefficientTotal data D U (𝟙 S)) (rootedCoefficientTotalUnit data D U S) θ

end SHIGURE.PolynomialRealizations.FixedShared
