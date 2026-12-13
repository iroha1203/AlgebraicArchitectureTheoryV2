import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticChosen
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFreeFamily

/-! # Free scalar-Law models on supported declaration contexts

## Implementation notes

At a fixed context the coefficient rows are reindexed along the chosen
interpretations of Setting 7.1. At a fixed ring the native context rows
already contain the square for the supported representatives of Construction
7.5. Restricting these rows to full subcategories preserves their square and
every linear map. Replacing the diagram by its image would identify indices
that happen to have the same translation.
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
  (acts : ∀ (C : D.ClosedContextFamily) {i t : J} (f : i ⟶ t),
    Permitted (S := L.atIndex C i) (T := L.atIndex C t) (L.arrow C f))
  (keeps : ∀ {C E : D.ClosedContextFamily} (e : C ≤ E) (i : J),
    Permitted (S := L.atIndex C i) (T := L.atIndex E i) (L.inclusion e i))

/-- At a fixed context the scalar-Law family retains each original interpretation index. -/
def freeChosen (C : D.ClosedContextFamily) :
    CoefficientTheoryFamily (Under (CommRingCat.of k)) J :=
  (freeRows k).reindexFamily (L.chosen acts C).op free_unit_natural free_comp_natural

/-- The equations at one index are those active in the given closed context. -/
private def freeContextProperty (R : Under (CommRingCat.of k)) (i : Jᵒᵖ) :
    ((ContextFamilies.chosenContextRows D R.right).coeff i).ObjectProperty where
  prop C := (L.atIndex C.as.unop i.unop).free R.hom.hom

include keeps in
/-- Each allowed declaration inclusion preserves the equations of the smaller context. -/
private theorem freeContextProperty_closed (R : Under (CommRingCat.of k)) (i : Jᵒᵖ) :
    (L.freeContextProperty R i).IsClosedUnderMapObj where
  map_obj {_C _E A} h f := (keeps (leOfHom f.as.unop) i.unop).1 R.right R.hom.hom A h

include acts in
/-- The supported representatives preserve the active equations under theory pullback. -/
private theorem freeContextProperty_pull (R : Under (CommRingCat.of k))
    (C : D.ClosedContextFamilyᵒᵖ) {i t : Jᵒᵖ} (f : i ⟶ t)
    (A : (L.freeContextProperty R i).Obj (.mk C)) :
    (L.freeContextProperty R t).prop (.mk C)
      (((ContextFamilies.chosenContextRows D R.right).pull C f).toFunctor.obj A.obj) :=
  (acts C.unop f.unop).1 R.right R.hom.hom A.obj A.property

/-- At a fixed scalar map, assemble the context action and theory pullbacks with their
native unit, composition and interchange comparisons from Setting 7.1. -/
def freeContexts (R : Under (CommRingCat.of k)) :
    CoefficientTheoryFamily D.ClosedContextFamilyᵒᵖ J :=
  letI : ∀ i, (L.freeContextProperty R i).IsClosedUnderMapObj :=
    L.freeContextProperty_closed keeps R
  let rows := ContextFamilies.chosenContextRows D R.right
  (rows.fullRows (L.freeContextProperty R) (L.freeContextProperty_pull acts R)).assemble
    (rows.fullRows_unitNatural _ _ (ContextFamilies.chosen_context_unit_natural D R.right))
    (rows.fullRows_compNatural _ _ (ContextFamilies.chosen_context_comp_natural D R.right))

/-- At an original index the free fiber imposes precisely the chosen scalar equations. -/
theorem freeChosen_fiber (C : D.ClosedContextFamily) (R : Under (CommRingCat.of k)) (i : J) :
    (L.freeChosen acts C).fiber R i =
      Cat.of ((L.atIndex C i).free R.hom.hom).FullSubcategory := rfl

/-- The two actions in Proposition 7.9(4) have the same entire model category. -/
theorem freeContexts_fiber (C : D.ClosedContextFamily) (R : Under (CommRingCat.of k)) (i : J) :
    (L.freeContexts acts keeps R).fiber (op C) i = (L.freeChosen acts C).fiber R i := rfl

/-- Both assemblies use the same pullback on objects and all linear arrows. -/
theorem freeContexts_theoryPullback (C : D.ClosedContextFamily) (R : Under (CommRingCat.of k))
    {i t : J} (f : i ⟶ t) :
    (L.freeContexts acts keeps R).theoryPullback (op C) f =
      (L.freeChosen acts C).theoryPullback R f := rfl

/-- Forgetting the additional equations reads the supported representative of Construction 7.5. -/
theorem freeChosen_theoryPullback (C : D.ClosedContextFamily) (R : Under (CommRingCat.of k))
    {i t : J} (f : i ⟶ t) :
    (L.freeChosen acts C).theoryPullback R f ⋙ ((L.atIndex C i).free R.hom.hom).ι =
      ((L.atIndex C t).free R.hom.hom).ι ⋙
        interpretationPullbackFunctor (C.property.representative f).restrictedInterpretation := rfl

/-- For bounded subfamilies in Proposition 7.9(4), the generic degree test is precisely
the one for the supported replacement terms on the given natural model. -/
theorem freeChosen_degree_iff (C : D.ClosedContextFamily) (R : Under (CommRingCat.of k))
    {i t : J} (f : i ⟶ t) (A : ((L.atIndex C t).free R.hom.hom).FullSubcategory)
    (d : PrimitiveDegreeBounds (Selected.signature (C.val i))) :
    (((L.atIndex C i).free R.hom.hom).ι.obj
      (((L.freeChosen acts C).theoryPullback R f).obj A)).2.val.HasDegreeBounds d ↔
      TranslationDegreeAt (C.property.representative f).restrictedInterpretation A.obj.2 d :=
  ContextFamilies.chosenCoefficientFamily_degree_iff D C R.right f A.obj d

/-- The context functor is the original declaration reduct on the full category. -/
theorem freeContexts_change (R : Under (CommRingCat.of k)) {C E : D.ClosedContextFamily}
    (e : C ≤ E) (i : J) :
    (L.freeContexts acts keeps R).coefficientChange (homOfLE e).op i ⋙
        ((L.atIndex C i).free R.hom.hom).ι =
      ((L.atIndex E i).free R.hom.hom).ι ⋙ ContextFamilies.contextRestrictionFunctor (e i) := rfl

/-- Coefficient change at each original index is restriction to the target algebras. -/
theorem freeChosen_change (C : D.ClosedContextFamily) {R S : Under (CommRingCat.of k)}
    (b : R ⟶ S) (i : J) :
    (L.freeChosen acts C).coefficientChange b i ⋙ ((L.atIndex C i).free S.hom.hom).ι =
      ((L.atIndex C i).free R.hom.hom).ι ⋙
        NaturalModels.coefficientChange (L.atIndex C i).theory.obj b.right.hom := rfl

/-- At a fixed declaration context, the lifted representative commutes with scalar change. -/
theorem freeChosen_square (C : D.ClosedContextFamily) {R S : Under (CommRingCat.of k)}
    (b : R ⟶ S) {i t : J} (f : i ⟶ t) :
    (L.freeChosen acts C).theoryPullback R f ⋙ (L.freeChosen acts C).coefficientChange b i =
      (L.freeChosen acts C).coefficientChange b t ⋙ (L.freeChosen acts C).theoryPullback S f :=
  congrArg Cat.Hom.toFunctor ((freeRows k).square b ((L.chosen acts C).map f).op)

/-- At a fixed ring, the supported representative commutes with the whole declaration
reduct of Construction 7.5, by reflection along the full inclusion. -/
theorem freeContexts_square (R : Under (CommRingCat.of k)) {C E : D.ClosedContextFamily}
    (e : C ≤ E) {i t : J} (f : i ⟶ t) :
    (L.freeChosen acts E).theoryPullback R f ⋙
        (L.freeContexts acts keeps R).coefficientChange (homOfLE e).op i =
      (L.freeContexts acts keeps R).coefficientChange (homOfLE e).op t ⋙
        (L.freeChosen acts C).theoryPullback R f := by
  apply TensorTheory.Specified.RawCompletion.supportFunctor_ext ((L.atIndex C i).free R.hom.hom)
  exact congrArg (fun F => ((L.atIndex E t).free R.hom.hom).ι ⋙ F)
    (ContextFamilies.chosenRepresentative_context_square (R := R.right) D e f)

/-- Proposition 7.9(4) on free models. The full declaration reduct commutes with arbitrary
coefficient change over the ground ring, including its action on noninvertible arrows. -/
theorem free_context_square {R S : Under (CommRingCat.of k)} (b : R ⟶ S)
    {C E : D.ClosedContextFamily} (e : C ≤ E) (i : J) :
    (L.freeContexts acts keeps R).coefficientChange (homOfLE e).op i ⋙
        (L.freeChosen acts C).coefficientChange b i =
      (L.freeChosen acts E).coefficientChange b i ⋙
        (L.freeContexts acts keeps S).coefficientChange (homOfLE e).op i :=
  congrArg Cat.Hom.toFunctor
    ((freeRows k).square b ((L.restrictions keeps i).map (homOfLE e)).op)

end SHIGURE.PolynomialRealizations.ContextEquations
