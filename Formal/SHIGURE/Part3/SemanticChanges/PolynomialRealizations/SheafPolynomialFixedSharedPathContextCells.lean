import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedStrictPathCells
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathContextAction

/-! # Reading supported restriction cells on primitive polynomial paths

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
variable {X : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Theorem 7.7. The primitiveContextAction functors, units and
compositors are the same lifted cells as those of the mixed diagrams. -/
theorem primitiveContextAction_cells (data : SharedModels X K) (n : ℕ) :
    type_of% (strictPathAction_cells (fun U : (NamedContext D K)ᵒᵖ => FixedTotal D U.unop data)
      (P := fun U => Σ A B : FixedTotal D U.unop data, PrimitiveFixedChange D U.unop A B)
      (fun U => primitiveArrowEquiv D U.unop data)
      (fun f => restrictTotal D (data := data) (leOfHom f.unop))
      (fun U => restrictTotal_id D U.unop data)
      (fun f g => restrictTotal_comp D (leOfHom g.unop) (leOfHom f.unop) data) n) :=
  strictPathAction_cells (fun U : (NamedContext D K)ᵒᵖ => FixedTotal D U.unop data)
    (P := fun U => Σ A B : FixedTotal D U.unop data, PrimitiveFixedChange D U.unop A B)
    (fun U => primitiveArrowEquiv D U.unop data)
    (fun f => restrictTotal D (data := data) (leOfHom f.unop))
    (fun U => restrictTotal_id D U.unop data)
    (fun f g => restrictTotal_comp D (leOfHom g.unop) (leOfHom f.unop) data) n

end SHIGURE.PolynomialRealizations.FixedShared
