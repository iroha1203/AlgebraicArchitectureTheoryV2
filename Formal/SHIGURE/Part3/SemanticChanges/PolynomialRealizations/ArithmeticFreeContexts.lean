import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticChosen
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFreeFamily

/-! # Free scalar-Law models on supported declaration contexts

## Implementation notes

At a fixed context the coefficient rows are reindexed along the chosen
interpretations of Setting 7.1. At a fixed ring the native context rows
already contain the square for the supported representatives of Construction
7.5. Precomposing along the projection to declaration contexts retains each
choice of active scalar Laws. Restriction to full subcategories preserves
the original square and every linear map. Replacing the diagram by its
image would identify indices that happen to have the same translation.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations.ContextEquations

open CategoryTheory Opposite SemanticChanges DeclarationContext ArithmeticTheory

variable {J : Type j} [Category.{v} J] {k : Type u} [CommRing k]
  {D : SetTheory.ChosenInterpretations.{u} J}
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  (L : ContextEquations k D)
  (h : L.Supported)

/-- At a fixed context the scalar-Law family retains each original interpretation index. -/
def freeChosen (C : L.Context) :
    CoefficientTheoryFamily (Under (CommRingCat.of k)) J :=
  (freeRows k).reindexFamily (L.chosen h C).op free_unit_natural free_comp_natural

/-- The projection keeps the supported representatives of the underlying declarations. -/
private def freeContextRows (R : Under (CommRingCat.of k)) :=
  (ContextFamilies.chosenContextRows D R.right).baseRows L.projection.op

/-- The equations at one index are those active in the given closed context. -/
private def freeContextProperty (R : Under (CommRingCat.of k)) (i : Jᵒᵖ) :
    ((L.freeContextRows R).coeff i).ObjectProperty where
  prop C := (L.atIndex C.as.unop i.unop).free R.hom.hom

include h in
/-- Each allowed declaration inclusion preserves the equations of the smaller context. -/
private theorem freeContextProperty_closed (R : Under (CommRingCat.of k)) (i : Jᵒᵖ) :
    (L.freeContextProperty R i).IsClosedUnderMapObj where
  map_obj {_C _E A} a f := (L.keeps h (leOfHom f.as.unop) i.unop).1 R.right R.hom.hom A a

include h in
/-- The supported representatives preserve the active equations under theory pullback. -/
private theorem freeContextProperty_pull (R : Under (CommRingCat.of k))
    (C : L.Contextᵒᵖ) {i t : Jᵒᵖ} (f : i ⟶ t)
    (A : (L.freeContextProperty R i).Obj (.mk C)) :
    (L.freeContextProperty R t).prop (.mk C)
      (((L.freeContextRows R).pull C f).toFunctor.obj A.obj) :=
  (L.acts h C.unop f.unop).1 R.right R.hom.hom A.obj A.property

/-- At a fixed scalar map, assemble the context action and theory pullbacks with their
native unit, composition and interchange comparisons from Setting 7.1. -/
def freeContexts (R : Under (CommRingCat.of k)) :
    CoefficientTheoryFamily L.Contextᵒᵖ J :=
  letI : ∀ i, (L.freeContextProperty R i).IsClosedUnderMapObj :=
    L.freeContextProperty_closed h R
  let original := ContextFamilies.chosenContextRows D R.right
  let rows := L.freeContextRows R
  (rows.fullRows (L.freeContextProperty R) (L.freeContextProperty_pull h R)).assemble
    (rows.fullRows_unitNatural _ _ (original.baseRows_unitNatural L.projection.op
      (ContextFamilies.chosen_context_unit_natural D R.right)))
    (rows.fullRows_compNatural _ _ (original.baseRows_compNatural L.projection.op
      (ContextFamilies.chosen_context_comp_natural D R.right)))

/-- At an original index the free fiber imposes precisely the chosen scalar equations. -/
theorem freeChosen_fiber (C : L.Context) (R : Under (CommRingCat.of k)) (i : J) :
    (L.freeChosen h C).fiber R i =
      Cat.of ((L.atIndex C i).free R.hom.hom).FullSubcategory := rfl

/-- The two actions in Proposition 7.9(4) have the same entire model category. -/
theorem freeContexts_fiber (C : L.Context) (R : Under (CommRingCat.of k)) (i : J) :
    (L.freeContexts h R).fiber (op C) i = (L.freeChosen h C).fiber R i := rfl

/-- Both assemblies use the same pullback on objects and all linear arrows. -/
theorem freeContexts_theoryPullback (C : L.Context) (R : Under (CommRingCat.of k))
    {i t : J} (f : i ⟶ t) :
    (L.freeContexts h R).theoryPullback (op C) f =
      (L.freeChosen h C).theoryPullback R f := rfl

/-- Forgetting the additional equations reads the supported representative of Construction 7.5. -/
theorem freeChosen_theoryPullback (C : L.Context) (R : Under (CommRingCat.of k))
    {i t : J} (f : i ⟶ t) :
    (L.freeChosen h C).theoryPullback R f ⋙ ((L.atIndex C i).free R.hom.hom).ι =
      ((L.atIndex C t).free R.hom.hom).ι ⋙
        interpretationPullbackFunctor
          ((L.base C).property.representative f).restrictedInterpretation := rfl

/-- For bounded subfamilies in Proposition 7.9(4), the generic degree test is precisely
the one for the supported replacement terms on the given natural model. -/
theorem freeChosen_degree_iff (C : L.Context) (R : Under (CommRingCat.of k))
    {i t : J} (f : i ⟶ t) (A : ((L.atIndex C t).free R.hom.hom).FullSubcategory)
    (d : PrimitiveDegreeBounds (Selected.signature ((L.base C).val i))) :
    (((L.atIndex C i).free R.hom.hom).ι.obj
      (((L.freeChosen h C).theoryPullback R f).obj A)).2.val.HasDegreeBounds d ↔
      TranslationDegreeAt ((L.base C).property.representative f).restrictedInterpretation A.obj.2 d :=
  ContextFamilies.chosenCoefficientFamily_degree_iff D (L.base C) R.right f A.obj d

/-- The context functor is the original declaration reduct on the full category. -/
theorem freeContexts_change (R : Under (CommRingCat.of k)) {C E : L.Context}
    (e : C ≤ E) (i : J) :
    (L.freeContexts h R).coefficientChange (homOfLE e).op i ⋙
        ((L.atIndex C i).free R.hom.hom).ι =
      ((L.atIndex E i).free R.hom.hom).ι ⋙
        ContextFamilies.contextRestrictionFunctor (L.leBase e i) := rfl

/-- Coefficient change at each original index is restriction to the target algebras. -/
theorem freeChosen_change (C : L.Context) {R S : Under (CommRingCat.of k)}
    (b : R ⟶ S) (i : J) :
    (L.freeChosen h C).coefficientChange b i ⋙ ((L.atIndex C i).free S.hom.hom).ι =
      ((L.atIndex C i).free R.hom.hom).ι ⋙
        NaturalModels.coefficientChange (L.atIndex C i).theory.obj b.right.hom := rfl

/-- At a fixed declaration context, the lifted representative commutes with scalar change. -/
theorem freeChosen_square (C : L.Context) {R S : Under (CommRingCat.of k)}
    (b : R ⟶ S) {i t : J} (f : i ⟶ t) :
    (L.freeChosen h C).theoryPullback R f ⋙ (L.freeChosen h C).coefficientChange b i =
      (L.freeChosen h C).coefficientChange b t ⋙ (L.freeChosen h C).theoryPullback S f :=
  congrArg Cat.Hom.toFunctor ((freeRows k).square b ((L.chosen h C).map f).op)

/-- At a fixed ring, the supported representative commutes with the whole declaration
reduct of Construction 7.5, by reflection along the full inclusion. -/
theorem freeContexts_square (R : Under (CommRingCat.of k)) {C E : L.Context}
    (e : C ≤ E) {i t : J} (f : i ⟶ t) :
    (L.freeChosen h E).theoryPullback R f ⋙
        (L.freeContexts h R).coefficientChange (homOfLE e).op i =
      (L.freeContexts h R).coefficientChange (homOfLE e).op t ⋙
        (L.freeChosen h C).theoryPullback R f := by
  apply TensorTheory.Specified.RawCompletion.supportFunctor_ext ((L.atIndex C i).free R.hom.hom)
  exact congrArg (fun F => ((L.atIndex E t).free R.hom.hom).ι ⋙ F)
    (ContextFamilies.chosenRepresentative_context_square (R := R.right) D (L.leBase e) f)

/-- Proposition 7.9(4) on free models. The full declaration reduct commutes with arbitrary
coefficient change over the ground ring, including its action on noninvertible arrows. -/
theorem free_context_square {R S : Under (CommRingCat.of k)} (b : R ⟶ S)
    {C E : L.Context} (e : C ≤ E) (i : J) :
    (L.freeContexts h R).coefficientChange (homOfLE e).op i ⋙
        (L.freeChosen h C).coefficientChange b i =
      (L.freeChosen h E).coefficientChange b i ⋙
        (L.freeContexts h S).coefficientChange (homOfLE e).op i :=
  congrArg Cat.Hom.toFunctor
    ((freeRows k).square b ((L.restrictions h i).map (homOfLE e)).op)

end SHIGURE.PolynomialRealizations.ContextEquations
