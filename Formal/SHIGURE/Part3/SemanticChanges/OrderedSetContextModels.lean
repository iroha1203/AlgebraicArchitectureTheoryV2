import Formal.SHIGURE.Part3.SemanticChanges.SetChosenInterpretationRestriction
import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeContextSquares
import Formal.SHIGURE.Part3.SemanticChanges.SetContextModelRestriction

/-! # Ordered closed contexts and actual set-model reducts

The index is the subtype of families retaining the original representative and
every specified identification, unit and composition tree. Its inherited order
is componentwise inclusion. Every map below is an existing native model reduct.
-/

open CategoryTheory Opposite

universe u j h

namespace SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations

open DeclarationContext

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- The order of closed families is precisely inclusion at every original theory index. -/
theorem context_le_iff (U V : D.ClosedContextFamily) :
    U ≤ V ↔ ∀ i, U.val i ≤ V.val i := Iff.rfl

/-- Read the context at one original theory index as a functor of ordered families. -/
def contextEvaluation (i : J) : D.ClosedContextFamily ⥤ DeclarationContext (D.presentation i) where
  obj U := U.val i
  map f := homOfLE ((leOfHom f) i)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Actual ordinary models over one closed family, with the original arrow index. -/
noncomputable def models (U : D.ClosedContextFamily) : Jᵒᵖ ⥤ Cat.{u,u+1} :=
  (D.restrictedTheoryFunctor U.val U.property).op ⋙ Theory.modelSemantics

/-- The fiber is the actual model category of the selected theory. -/
@[simp] theorem models_obj (U : D.ClosedContextFamily) (i : Jᵒᵖ) :
    (D.models U).obj i = Cat.of (Model (Selected.theory (U.val i.unop))) := rfl

/-- An original arrow acts by the actual supported representative's native pullback. -/
theorem models_map (U : D.ClosedContextFamily) {i m : Jᵒᵖ} (f : i ⟶ m) :
    ((D.models U).map f).toFunctor =
      (U.property.representative f.unop).restrictedInterpretation.pullback := rfl

/-- At one theory, context transport is exactly the existing selected-model presheaf. -/
noncomputable def contextModelsAt (i : J) : D.ClosedContextFamilyᵒᵖ ⥤ Cat.{u,u+1} :=
  (D.contextEvaluation i).op ⋙ Selected.modelPresheaf (D.presentation i)

/-- A context arrow keeps the native declaration reduct on all objects and maps. -/
theorem contextModelsAt_map (i : J) {U V : D.ClosedContextFamilyᵒᵖ} (f : U ⟶ V) :
    ((D.contextModelsAt i).map f).toFunctor =
      Selected.modelRestriction ((leOfHom f.unop) i) := rfl

/-- The syntax square of the same original representative supplies the actual model square. -/
theorem model_restriction_square {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {i m : J} (f : i ⟶ m) :
    (V.property.representative f).restrictedInterpretation.pullback ⋙
        Selected.modelRestriction (inside i) =
      Selected.modelRestriction (inside m) ⋙
        (U.property.representative f).restrictedInterpretation.pullback :=
  model_context_square (inside i) (inside m)
    (V.property.representative f).restrictedInterpretation
    (U.property.representative f).restrictedInterpretation
    ((U.property.representative f).nested_sort_square
      (V.property.representative f) (inside i) (inside m))
    ((U.property.representative f).nested_formula_square
      (V.property.representative f) (inside i) (inside m))

/-- Restriction is natural in every original theory arrow; its components are native reducts. -/
noncomputable def contextRestriction {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    D.models V ⟶ D.models U where
  app i := (Selected.modelRestriction (inside i.unop)).toCatHom
  naturality f := congrArg Functor.toCatHom (D.model_restriction_square inside f.unop)

/-- Identity context restriction is the identity transformation on the actual model row. -/
theorem contextRestriction_id (U : D.ClosedContextFamily) :
    D.contextRestriction (le_refl U) = 𝟙 (D.models U) := by
  apply NatTrans.ext
  funext i
  exact congrArg Functor.toCatHom (Selected.modelRestriction_id (U.val i.unop))

/-- Successive context restrictions are the same actual native reduct along the composite inclusion. -/
theorem contextRestriction_comp {U V W : D.ClosedContextFamily}
    (inside : V ≤ U) (smaller : W ≤ V) :
    D.contextRestriction inside ≫ D.contextRestriction smaller =
      D.contextRestriction (smaller.trans inside) := by
  apply NatTrans.ext
  funext i
  exact congrArg Functor.toCatHom
    (Selected.modelRestriction_comp (inside i.unop) (smaller i.unop))

/-- The ordered admissible contexts act contravariantly on the complete native model row. -/
noncomputable def contextModelRows : D.ClosedContextFamilyᵒᵖ ⥤ (Jᵒᵖ ⥤ Cat.{u,u+1}) where
  obj U := D.models U.unop
  map f := D.contextRestriction (leOfHom f.unop)
  map_id U := D.contextRestriction_id U.unop
  map_comp f g := (D.contextRestriction_comp (leOfHom f.unop) (leOfHom g.unop)).symm

end SHIGURE.SemanticChanges.SetTheory.ChosenInterpretations
