import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathTowerSimplex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedPathAction

/-! # Reindexing consecutive rooted coefficient changes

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
variable (U : NamedContext D K) {S T R : Over X} (f : T ⟶ S) (g : R ⟶ T)

/-- Theorem 7.7. The path compositor comparing successive pullbacks
with pullback along the composite respects every ordinal operation. -/
theorem rootedPrimitiveTower_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (pathTower_simplex
      (primitiveArrowEquiv D U (rootedData data S))
      (primitiveArrowEquiv D U (rootedData data T))
      (primitiveArrowEquiv D U (rootedData data R))
      (rootedCoefficientTotal data D U f) (rootedCoefficientTotal data D U g)
      (rootedCoefficientTotal data D U (g ≫ f)) (rootedCoefficientTotalTower data D U f g) θ) :=
  pathTower_simplex
    (primitiveArrowEquiv D U (rootedData data S))
    (primitiveArrowEquiv D U (rootedData data T))
    (primitiveArrowEquiv D U (rootedData data R))
    (rootedCoefficientTotal data D U f) (rootedCoefficientTotal data D U g)
    (rootedCoefficientTotal data D U (g ≫ f)) (rootedCoefficientTotalTower data D U f g) θ

end SHIGURE.PolynomialRealizations.FixedShared
