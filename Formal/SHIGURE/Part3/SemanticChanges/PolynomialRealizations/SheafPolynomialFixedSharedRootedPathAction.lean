import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContravariantPathAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientPseudofunctor

/-! # Rooted coefficient action on all primitive polynomial paths

## Implementation notes

Use the original primitive arrow bijection at each base object.
This gives the same path category and the same action on every
gluing isomorphism as in the coefficient and context comparison.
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
variable (U : NamedContext D K)

/-- Theorem 7.7. The three laws on actual fixed arrows give the coefficient
pseudofunctor on complete primitive paths in every degree, using the same
lifts as the comparisons with supported restrictions. -/
def rootedPrimitiveCoefficientAction (n : ℕ) :
    Pseudofunctor (LocallyDiscrete ((Over X)ᵒᵖ)) Cat :=
  contravariantPathAction (fun S : Over X => FixedTotal D U (rootedData data S))
    (P := fun S => Σ A B : FixedTotal D U (rootedData data S), PrimitiveFixedChange D U A B)
    (fun S => primitiveArrowEquiv D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun S => rootedCoefficientTotalUnit data D U S)
    (fun f g => rootedCoefficientTotalTower data D U f g) n
    (fun f g h A => rootedCoefficientAssoc data D U f g h A)
    (fun f A => rootedCoefficientLeft data D U f A)
    (fun f A => rootedCoefficientRight data D U f A)

end SHIGURE.PolynomialRealizations.FixedShared
