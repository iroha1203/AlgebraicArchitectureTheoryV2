import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientAssociativity
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientTowerReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTotalCoefficientNativeCoherence

/-! # Associativity on the original shared polynomial fiber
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

/-- Specialize the associator obtained from two-stage squares.
Associativity for rootedCoefficientTotalPseudofunctor in Construction 7.4.
The shared models of Setting 7.1 use polynomial theories with only total operations. -/
theorem rootedCoefficientAssoc (U : NamedContext D K) {S T V W : Over X}
    (f : T ⟶ S) (g : V ⟶ T) (h : W ⟶ V) (A : FixedTotal D U (rootedData data S)) :
    CoeffAssoc
    (fun S : Over X => FixedTotal D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun f g => rootedCoefficientTotalTower data D U f g) f g h A :=
  associativityOfCoefficientSquares (B := Over X)
    (fun S => totalReduct D U S.left) (rootedData data)
    (fun {S T} (a : T ⟶ S) => totalCoefficientChange D U.ctx a.left)
    (fun a => rootedCoefficientTotal data D U a)
    (fun {S T V} (a : T ⟶ S) (b : V ⟶ T) => totalCoefficientTower D U.ctx a.left b.left)
    (fun a b => rootedCoefficientTotalTower data D U a b)
    (fun a => rootedCoefficientTotalInclusion data D U a)
    (fun a b M => rootedCoefficientTotalTower_square_expanded data D U a b M)
    (fun a b c M => totalCoefficientTower_assoc D U.ctx a.left b.left c.left M)
    f g h A

end SHIGURE.PolynomialRealizations.FixedShared
