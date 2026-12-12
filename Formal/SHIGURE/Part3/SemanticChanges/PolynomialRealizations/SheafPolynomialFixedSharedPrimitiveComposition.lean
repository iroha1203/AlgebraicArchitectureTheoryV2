import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveChanges

/-! # The sort maps of a pair of composable fixed polynomial changes

## Implementation notes

The chosen interpretation of a composite can have a carrier identified
by transport with the carrier of the two successive interpretations.
Keep the original compositor until taking the sort map. A strict equality
between the two representatives is unnecessary.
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

/-- Theorem 7.7. After identifying the target carrier by the row
compositor, the original sort map is the composite at the translated sort. -/
theorem fixedComp_onSort {A B C : FixedTotal D U data} (H : A ⟶ B) (L : B ⟶ C)
    (s : (DeclarationContext.Selected.theory (U.ctx.val A.val.base)).signature.SortType) :
    HEq ((H ≫ L).val.fiber.onSort s)
      (H.val.fiber.onSort s ≫ L.val.fiber.onSort
        ((U.ctx.property.representative H.val.base).restrictedInterpretation.onSort s)) := by
  let F := chosenModels D U.ctx X
  change HEq ((totalState F.toPseudoFunctor' (H.val ≫ L.val)).onSort s) _
  rw [totalState_comp, Functor.toPseudoFunctor'_mapComp]
  simp only [eqToIso.inv, Cat.eqToHom_app]
  rw [comp_onSort, comp_onSort, eqToHom_onSort, ← Category.assoc]
  refine (comp_eqToHom_heq _ _).trans ?_
  change HEq (H.val.fiber.onSort s ≫ ((LocallyFreePolynomialModels.interpretationPullbackFunctor
    (U.ctx.property.representative H.val.base).restrictedInterpretation).map L.val.fiber).onSort s) _
  rw [LocallyFreePolynomialModels.interpretationPullbackFunctor_map_onSort]

end SHIGURE.PolynomialRealizations.FixedShared
