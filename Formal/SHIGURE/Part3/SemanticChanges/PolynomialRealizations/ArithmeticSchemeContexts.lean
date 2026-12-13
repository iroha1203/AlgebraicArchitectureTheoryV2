import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticChosen
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSchemeFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily

/-! # Scalar Laws on closed declaration contexts over k-schemes

## Implementation notes

Proposition 7.9(4) involves three actions on the same models. At fixed
context we select the original supported interpretations in the family over
k-schemes. At fixed scheme we first project each context to its underlying
declarations, then impose the scalar Laws retained in that context. This
keeps contexts with the same declarations and different Laws distinct.
Keeping the original indices preserves the chosen derivations of Setting 7.1
even when two translations coincide.
The third square compares functors on the full categories of lawful models.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations.ContextEquations

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges DeclarationContext ArithmeticTheory
open SheafContextFamilies (chosenContextRows chosen_context_unit_natural chosen_context_comp_natural)

variable {J : Type j} [Category.{v} J] {k : Type u} [CommRing k]
  {D : SetTheory.ChosenInterpretations.{u} J}
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (L : ContextEquations k D)
  (h : L.Supported)

/-- At fixed context, use the native k-scheme comparisons for the chosen interpretations. -/
def schemeChosen (C : L.Context) :
    CoefficientTheoryFamily (Over (Spec (CommRingCat.of k)))ᵒᵖ J :=
  (schemeLawRows k).reindexFamily (L.chosen h C).op schemeLawRows_unit schemeLawRows_comp

/-- Use the declaration projection of Construction 7.5 before restricting the models. -/
private def schemeProjectedRows (X : Scheme.{u}) :=
  (chosenContextRows D X).baseRows L.projection.op

/-- Test the equations selected in each supported context at the structural scalars. -/
private def schemeContextLaws (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) (i : Jᵒᵖ) :
    ((L.schemeProjectedRows X.unop.left).coeff i).ObjectProperty where
  prop C := (L.atIndex C.as.unop i.unop).localModels
    (X := X.unop.left) (specGlobalHom X.unop.hom).hom

include h in
/-- Permission of the inclusion gives closure under the actual declaration reduct. -/
private theorem schemeContextLaws_closed (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) (i : Jᵒᵖ) :
    (L.schemeContextLaws X i).IsClosedUnderMapObj where
  map_obj {_E _C A} ha e :=
    (L.keeps h (leOfHom e.as.unop) i.unop).2 X.unop.left (specGlobalHom X.unop.hom).hom A ha

include h in
/-- Permission at one closed context gives closure under its supported representative. -/
private theorem schemeContextLaws_pull (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    (C : L.Contextᵒᵖ) {t i : Jᵒᵖ} (f : t ⟶ i)
    (A : (L.schemeContextLaws X t).Obj (.mk C)) :
    (L.schemeContextLaws X i).prop (.mk C)
      (((L.schemeProjectedRows X.unop.left).pull C f).toFunctor.obj A.obj) :=
  (L.acts h C.unop f.unop).2 X.unop.left (specGlobalHom X.unop.hom).hom A.obj A.property

/-- The original context and theory actions at fixed scheme, with the active scalar Laws. -/
def schemeContexts (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) :
    CoefficientTheoryFamily L.Contextᵒᵖ J := by
  letI : ∀ i, (L.schemeContextLaws X i).IsClosedUnderMapObj := L.schemeContextLaws_closed h X
  exact ((L.schemeProjectedRows X.unop.left).fullRows
    (L.schemeContextLaws X) (L.schemeContextLaws_pull h X)).assemble
      ((L.schemeProjectedRows X.unop.left).fullRows_unitNatural
        (L.schemeContextLaws X) (L.schemeContextLaws_pull h X)
        ((chosenContextRows D X.unop.left).baseRows_unitNatural L.projection.op
          (chosen_context_unit_natural D X.unop.left)))
      ((L.schemeProjectedRows X.unop.left).fullRows_compNatural
        (L.schemeContextLaws X) (L.schemeContextLaws_pull h X)
        ((chosenContextRows D X.unop.left).baseRows_compNatural L.projection.op
          (chosen_context_comp_natural D X.unop.left)))

variable (C : L.Context) (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)

/-- The chosen fiber contains exactly the locally free models of all active equations. -/
theorem schemeChosen_fiber (i : J) :
    (L.schemeChosen h C).fiber X i = Cat.of ((L.atIndex C i).SchemeModels X) := rfl

/-- Both arrangements of Setting 7.1 have the same entire category at each index. -/
theorem schemeContexts_fiber (i : J) :
    (L.schemeContexts h X).fiber (op C) i = (L.schemeChosen h C).fiber X i := rfl

/-- The context and coefficient families act identically on every chosen theory arrow. -/
theorem schemeContexts_theoryPullback {i t : J} (f : i ⟶ t) :
    (L.schemeContexts h X).theoryPullback (op C) f =
      (L.schemeChosen h C).theoryPullback X f := rfl

/-- Forgetting the scalar tests reads the original restricted representative on all maps. -/
theorem schemeChosen_representative {i t : J} (f : i ⟶ t) :
    (L.schemeChosen h C).theoryPullback X f ⋙
        ((L.atIndex C i).localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι =
      ((L.atIndex C t).localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι ⋙
        LocallyFreePolynomialModels.interpretationPullbackFunctor
          ((L.base C).property.representative f).restrictedInterpretation := rfl

/-- The degree test in Proposition 7.9(4) uses the same actual replacement terms. -/
theorem schemeChosen_degree_iff {i t : J} (f : i ⟶ t)
    (A : (L.atIndex C t).SchemeModels X)
    (d : SheafPolynomialDegreeBounds (Selected.signature ((L.base C).val i))) :
    (show (L.atIndex C i).SchemeModels X from
      ((L.schemeChosen h C).theoryPullback X f).obj A).obj.str.HasDegreeBounds d ↔
      SheafTranslationDegreeAt ((L.base C).property.representative f).restrictedInterpretation A.obj d :=
  SheafContextFamilies.chosenCoefficientFamily_degree_iff D (L.base C) (op X.unop.left) f A.obj d

variable {C X} {E : L.Context} {Y : (Over (Spec (CommRingCat.of k)))ᵒᵖ}

/-- Coefficient change in a fixed context is the entire original lawful scheme action. -/
theorem schemeChosen_change (C : L.Context) (f : X ⟶ Y) (i : J) :
    (L.schemeChosen h C).coefficientChange f i =
      (schemeFamily k).coefficientChange f (L.atIndex C i) := rfl

/-- The inclusion of contexts acts by the corresponding arrow of arithmetic theories. -/
theorem schemeContexts_change (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) (e : C ≤ E) (i : J) :
    (L.schemeContexts h X).coefficientChange (homOfLE e).op i =
      (schemeFamily k).theoryPullback X ((L.restrictions h i).map (homOfLE e)) := rfl

/-- The full inclusion reads the actual selected-name restriction of Construction 7.5. -/
theorem schemeContexts_restriction (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ) (e : C ≤ E) (i : J) :
    (L.schemeContexts h X).coefficientChange (homOfLE e).op i ⋙
        ((L.atIndex C i).localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι =
      ((L.atIndex E i).localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι ⋙
        SheafContextFamilies.contextRestrictionFunctor (L.leBase e i) := rfl

/-- The coefficient square in Proposition 7.9(4) uses the lifted chosen arrow. -/
theorem schemeChosen_square (C : L.Context) (f : X ⟶ Y) {i t : J} (g : i ⟶ t) :
    (L.schemeChosen h C).theoryPullback X g ⋙ (L.schemeChosen h C).coefficientChange f i =
      (L.schemeChosen h C).coefficientChange f t ⋙ (L.schemeChosen h C).theoryPullback Y g :=
  congrArg Cat.Hom.toFunctor ((schemeLawRows k).square f ((L.chosen h C).map g).op)

/-- In the other interpretation square, the original supported representatives
give the same functor through either context of Construction 7.5. -/
theorem schemeContexts_square (X : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    (e : C ≤ E) {i t : J} (g : i ⟶ t) :
    (L.schemeChosen h E).theoryPullback X g ⋙
        (L.schemeContexts h X).coefficientChange (homOfLE e).op i =
      (L.schemeContexts h X).coefficientChange (homOfLE e).op t ⋙
        (L.schemeChosen h C).theoryPullback X g := by
  apply TensorTheory.Specified.RawCompletion.supportFunctor_ext
    ((L.atIndex C i).localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom)
  exact congrArg (fun F =>
    ((L.atIndex E t).localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι ⋙ F)
    (SheafContextFamilies.chosenRepresentative_context_square (X := X.unop.left) D (L.leBase e) g)

/-- Proposition 7.9(4). Restriction and arbitrary scheme pullback commute on all
lawful objects and maps, including noninvertible state maps. -/
theorem scheme_context_square (f : X ⟶ Y) (e : C ≤ E) (i : J) :
    (L.schemeContexts h X).coefficientChange (homOfLE e).op i ⋙
        (L.schemeChosen h C).coefficientChange f i =
      (L.schemeChosen h E).coefficientChange f i ⋙
        (L.schemeContexts h Y).coefficientChange (homOfLE e).op i :=
  congrArg Cat.Hom.toFunctor
    ((schemeLawRows k).square f ((L.restrictions h i).map (homOfLE e)).op)

end SHIGURE.PolynomialRealizations.ContextEquations
