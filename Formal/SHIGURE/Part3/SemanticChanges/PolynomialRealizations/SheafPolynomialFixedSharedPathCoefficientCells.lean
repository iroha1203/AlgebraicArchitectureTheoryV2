import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContravariantPathCells
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedPathAction

/-! # Reading the actual coefficient cells on primitive paths

## Implementation notes

The type of the general readout is taken at the same arguments that
define the concrete action. This keeps the equalities of functors and
natural isomorphisms visible without reducing the fixed categories.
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
variable (n : ℕ)

/-- Theorem 7.7. The coefficient maps, units and compositors of
rootedPrimitiveCoefficientAction are the original path transport,
pathUnit and pathTower used by the mixed diagrams. -/
theorem rootedPrimitiveCoefficientAction_cells :
    type_of% (contravariantPathAction_cells (fun S : Over X => FixedTotal D U (rootedData data S))
      (P := fun S => Σ A B : FixedTotal D U (rootedData data S), PrimitiveFixedChange D U A B)
      (fun S => primitiveArrowEquiv D U (rootedData data S))
      (fun f => rootedCoefficientTotal data D U f)
      (fun S => rootedCoefficientTotalUnit data D U S)
      (fun f g => rootedCoefficientTotalTower data D U f g) n
      (fun f g h A => rootedCoefficientAssoc data D U f g h A)
      (fun f A => rootedCoefficientLeft data D U f A)
      (fun f A => rootedCoefficientRight data D U f A)) :=
  contravariantPathAction_cells (fun S : Over X => FixedTotal D U (rootedData data S))
    (P := fun S => Σ A B : FixedTotal D U (rootedData data S), PrimitiveFixedChange D U A B)
    (fun S => primitiveArrowEquiv D U (rootedData data S))
    (fun f => rootedCoefficientTotal data D U f)
    (fun S => rootedCoefficientTotalUnit data D U S)
    (fun f g => rootedCoefficientTotalTower data D U f g) n
    (fun f g h A => rootedCoefficientAssoc data D U f g h A)
    (fun f A => rootedCoefficientLeft data D U f A)
    (fun f A => rootedCoefficientRight data D U f A)

end SHIGURE.PolynomialRealizations.FixedShared
