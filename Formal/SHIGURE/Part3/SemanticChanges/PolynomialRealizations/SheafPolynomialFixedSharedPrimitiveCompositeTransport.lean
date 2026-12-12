import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveComposite

/-! # Identifying the target of the primitive composite

## Implementation notes

Use the actual row equality to identify the two target carriers.
An equality of the selected interpretation records would impose
more than the equality of their arrows in the theory category.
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

/-- Theorem 7.7. The row compositor identifies the target of the
two-step carrier map with the target selected for the composite. -/
theorem primitiveComposite_transport {A B C : FixedTotal D U data}
    (H : PrimitiveFixedChange D U A B) (L : PrimitiveFixedChange D U B C)
    (s : (DeclarationContext.Selected.theory (U.ctx.val A.val.base)).signature.SortType) :
    ∃ e, (primitiveComposite D U H L).2.val.onSort s =
      (H.2.val.onSort s ≫ L.2.val.onSort
        ((U.ctx.property.representative H.1).restrictedInterpretation.onSort s)) ≫ eqToHom e := by
  let F := chosenModels D U.ctx X
  have carrier := congrArg
    (fun G : F.obj (Opposite.op C.val.base) ⟶ F.obj (Opposite.op A.val.base) =>
      (G.toFunctor.obj C.val.fiber).str.carrier s)
    (F.map_comp L.1.op H.1.op).symm
  refine ⟨carrier, eq_of_heq ?_⟩
  exact (primitiveComposite_onSort D U H L s).trans (comp_eqToHom_heq _ carrier).symm

end SHIGURE.PolynomialRealizations.FixedShared
