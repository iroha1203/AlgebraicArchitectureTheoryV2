import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveComposition

/-! # Reading the composite on the original primitive polynomial maps

## Implementation notes

For a composable pair the middle model is fixed. Use the inverse of
the Hom equivalence to read the composite. Using only the interpretation
on the induced theory could lose the original index arrow.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} {data : SharedModels X K}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

variable {A B C : FixedTotal D U data}
  (H : PrimitiveFixedChange D U A B) (L : PrimitiveFixedChange D U B C)

/-- Theorem 7.7. Read the complete composite, including the shared identities. -/
def primitiveComposite : PrimitiveFixedChange D U A C :=
  recover D U (assemble D U H ≫ assemble D U L)

/-- Theorem 7.7. Evaluation recovers the full composite in the fixed fiber. -/
theorem assemble_primitiveComposite :
    assemble D U (primitiveComposite D U H L) = assemble D U H ≫ assemble D U L :=
  (primitiveFixedHomEquiv D U A C).apply_symm_apply _

/-- Theorem 7.7. The index is the actual composite in the indexing category. -/
theorem primitiveComposite_base : (primitiveComposite D U H L).1 = H.1 ≫ L.1 := rfl

/-- Theorem 7.7. The variable sort component is the composite of the two
original maps after identifying the target carriers. -/
theorem primitiveComposite_onSort
    (s : (DeclarationContext.Selected.theory (U.ctx.val A.val.base)).signature.SortType) :
    HEq ((primitiveComposite D U H L).2.val.onSort s)
      (H.2.val.onSort s ≫ L.2.val.onSort
        ((U.ctx.property.representative H.1).restrictedInterpretation.onSort s)) :=
  fixedComp_onSort D U (assemble D U H) (assemble D U L) s

end SHIGURE.PolynomialRealizations.FixedShared
