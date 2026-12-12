import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNerveReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientPseudofunctor

/-! # Coherent coefficient actions on each actual rooted polynomial nerve degree -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K) (n : ℕ)

/-- The actual rooted nerve has coherent scheme coefficient changes in every
degree. Its associativity and both units act at every vertex of the full chains.
Coefficient part of Theorem 7.7 for the categories of Construction 7.4.
The shared models of Setting 7.1 use polynomial theories with only total operations. -/
def rootedCoefficientNervePseudofunctor :
    Pseudofunctor (LocallyDiscrete ((Over X)ᵒᵖ)) Cat :=
  changeNerveFamily (rootedCoefficientTotalPseudofunctor data D U) n

/-- The actual scheme maps, units and towers on all nerve degrees.
Coefficient part of Theorem 7.7 for the categories of Construction 7.4.
The shared models of Setting 7.1 use polynomial theories with only total operations. -/
theorem rootedNerveCells :
    NerveReadsCoefficientAction
    (fun S : Over X => FixedTotal D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun S => rootedCoefficientTotalUnit data D U S)
    (fun f g => rootedCoefficientTotalTower data D U f g)
    (fun f g h A => rootedCoefficientAssoc data D U f g h A)
    (fun f A => rootedCoefficientLeft data D U f A)
    (fun f A => rootedCoefficientRight data D U f A) n :=
  nerveReadsCoefficientAction
    (fun S : Over X => FixedTotal D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun S => rootedCoefficientTotalUnit data D U S)
    (fun f g => rootedCoefficientTotalTower data D U f g)
    (fun f g h A => rootedCoefficientAssoc data D U f g h A)
    (fun f A => rootedCoefficientLeft data D U f A)
    (fun f A => rootedCoefficientRight data D U f A) n

end SHIGURE.PolynomialRealizations.FixedShared
