import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientAssociativity
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientTriangles

/-! # The scheme coefficient pseudofunctor on strict rooted total fibers -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Scheme pullback along the opposite of the rooted slice acts on the
entire strict total fiber of each pulled original shared datum. The comparisons
use the native whole total unit and tower with the actual vertical refixes.
Coefficient action for Constructions 7.4 and 7.5. The shared data of Setting 7.1
are taken in the polynomial mode of total operations. -/
def rootedCoefficientTotalPseudofunctor (U : NamedContext D K) :
    Pseudofunctor (LocallyDiscrete ((Over X)ᵒᵖ)) Cat :=
  coeffAction
    (fun S : Over X => FixedTotal D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun S => rootedCoefficientTotalUnit data D U S)
    (fun f g => rootedCoefficientTotalTower data D U f g)
    (fun f g h A => rootedCoefficientAssoc data D U f g h A)
    (fun f A => rootedCoefficientLeft data D U f A)
    (fun f A => rootedCoefficientRight data D U f A)

end SHIGURE.PolynomialRealizations.FixedShared
