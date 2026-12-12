import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientUnits

/-! # Both triangles for the rooted polynomial action
-/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The first unit on the actual family.
Unit law for rootedCoefficientTotalPseudofunctor in Construction 7.4.
Setting 7.1 provides the shared data in the polynomial mode with only total operations. -/
theorem rootedCoefficientLeft (U : NamedContext D K) {S T : Over X}
    (f : T ⟶ S) (A : FixedTotal D U (rootedData data S)) :
    CoeffLeft
    (fun S : Over X => FixedTotal D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun S => rootedCoefficientTotalUnit data D U S)
    (fun f g => rootedCoefficientTotalTower data D U f g) f A := by
  unfold CoeffLeft
  dsimp only
  exact rootedCoefficientTotalTower_leftUnit data D U f A

/-- The last unit on the actual family.
Unit law for rootedCoefficientTotalPseudofunctor in Construction 7.4.
Setting 7.1 provides the shared data in the polynomial mode with only total operations. -/
theorem rootedCoefficientRight (U : NamedContext D K) {S T : Over X}
    (f : T ⟶ S) (A : FixedTotal D U (rootedData data S)) :
    CoeffRight
    (fun S : Over X => FixedTotal D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun S => rootedCoefficientTotalUnit data D U S)
    (fun f g => rootedCoefficientTotalTower data D U f g) f A := by
  unfold CoeffRight
  dsimp only
  exact rootedCoefficientTotalTower_rightUnit data D U f A

end SHIGURE.PolynomialRealizations.FixedShared
