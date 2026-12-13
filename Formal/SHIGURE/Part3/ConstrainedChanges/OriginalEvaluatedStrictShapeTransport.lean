import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalEvaluatedShapeStrictFamily

/-! # Actual coefficient transport between the original and restricted evaluated displays -/

universe b hb j hj k hk j' hj' k' hk' u v c hc e w
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{hb} B] (anchor : CompletionCoefficientAnchor B)
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ M.obj (.mk anchor.base))
  (H : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  [∀ S : B, IsGroupoid (H.obj (.mk S))]
  (readout : FamilyComparison H (diagramGroupoidFamily M J))
  (hinj : Function.Injective ι.obj)
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (square : l ⋙ ι ≅ ι' ⋙ L)
  (hinj' : Function.Injective ι'.obj)

/-- Use the anchored readout to keep the original record endpoint as the evaluation domain for
Theorem 8.12. -/
private abbrev originalEndpoint := basedDiagramRecordEndpointFamily anchor M H readout ι fixed
/-- Apply the given anchor arrow to the fixed diagram for strictification at each coefficient in
Theorem 8.12. -/
private abbrev originalFixedAt (S : B) : K ⥤ M.obj (.mk S) :=
  fixed ⋙ Cat.Hom.toFunctor (M.map (Quiver.Hom.toLoc (anchor.arrow S)))

/-- Retain the original groupoid on admitted records at the current coefficient. -/
local instance originalStrictRecordGroupoid (S : B) : Groupoid (H.obj (.mk S)) :=
  @Groupoid.ofIsGroupoid (H.obj (.mk S)) (Cat.str (H.obj (.mk S))) inferInstance

variable (E : B ⥤ Type e) (W : B ⥤ Type w)
  (evaluation : FamilyComparison (originalEndpoint anchor M ι fixed H readout)
    (discreteValueFamily E))
  (selector : FamilyComparison (discreteValueFamily W) (discreteValueFamily E))

/-- Keep the pullback of the original evaluation and selector as the common family for both strict
presentations of Construction 8.8. -/
private abbrev originalEvaluated :=
  twoPullbackFamily _ _ _ evaluation selector

/-- Evaluate the original strict display without forgetting the selector. -/
private def originalStrictEquivalence (S : B) :=
  nativeJointEvaluatedPresentation
    (originalDiagramGivenStrictification ι (originalFixedAt anchor M fixed S)
      (readout.app S) hinj)
    (evaluation.app S) (selector.app S)

/-- Use injectivity of the original inclusion on objects to strictify before imposing the selector
in Theorem 8.12. -/
private abbrev originalStrictCat (S : B) := Cat.of (CategoricalPullback
  ((originalDiagramGivenStrictification ι (originalFixedAt anchor M fixed S)
    (readout.app S) hinj).functor ⋙ evaluation.app S) (selector.app S))

/-- Use the shape square and injectivity of the restricted inclusion on objects to present the same
selector after restriction in Theorem 8.12. -/
private abbrev restrictedStrictCat (S : B) := Cat.of (CategoricalPullback
  ((originalBasedShapeGivenStrictification anchor M ι fixed H readout ι' L l square hinj' S).functor ⋙
    evaluation.app S) (selector.app S))

/-- Evaluate the shape-restricted strict display over the same original witness category. -/
private def restrictedStrictEquivalence (S : B) :
    (restrictedStrictCat anchor M ι fixed H readout ι' L l square hinj' E W evaluation selector S :
      Type _) ≌
      (originalEvaluated anchor M ι fixed H readout E W evaluation selector).obj (.mk S) :=
  nativeJointEvaluatedPresentation
    (S := originalBasedShapeStrictDisplay anchor M ι fixed H readout ι' L l square S)
    (C := (originalEndpoint anchor M ι fixed H readout).obj (.mk S))
    (originalBasedShapeGivenStrictification anchor M ι fixed H readout ι' L l square hinj' S)
    (evaluation.app S) (selector.app S)

/-- Coefficient transport reads the original evaluated completion and restores
the same admitted record and selector in the actual restricted strict display. -/
def originalEvaluatedStrictShapeTransport :=
  (equivalentFiberEvaluation (originalEvaluated anchor M ι fixed H readout E W evaluation selector)
    (originalStrictCat anchor M ι fixed H readout hinj E W evaluation selector)
    (originalStrictEquivalence anchor M ι fixed H readout hinj E W evaluation selector)).comp
    (equivalentFiberRestoration (originalEvaluated anchor M ι fixed H readout E W evaluation selector)
      (restrictedStrictCat anchor M ι fixed H readout ι' L l square hinj' E W evaluation selector)
      (restrictedStrictEquivalence anchor M ι fixed H readout ι' L l square hinj'
        E W evaluation selector))

/-- Use the original endpoint groupoid to compare its two presentations. -/
local instance originalStrictEndpointGroupoid (S : B) :
    Groupoid ((originalEndpoint anchor M ι fixed H readout).obj (.mk S)) :=
  let left : H.obj (.mk S) ⥤ (diagramGroupoidFamily M K).obj (.mk S) :=
    (readout.comp (diagramRestrictionFamilyComparison M J ι)).app S
  let right : Discrete PUnit.{1} ⥤ (diagramGroupoidFamily M K).obj (.mk S) :=
    (basedCompletionRealizationPoint anchor (diagramGroupoidFamily M K) (Core.mk fixed)).app S
  categoricalPullbackGroupoid left right

/-- The coefficient-indexed strict transport uses the public strict selector
shape restriction on the same admitted completion, evaluation and selector. -/
theorem originalEvaluatedStrictShapeTransport_app (S : B) :
    (originalEvaluatedStrictShapeTransport anchor M ι fixed H readout hinj ι' L l square hinj'
      E W evaluation selector).app S =
    (givenCompletionSelectorShapeRestriction ι (originalFixedAt anchor M fixed S)
      (originalDiagramRecordCompletionReader ι (originalFixedAt anchor M fixed S) (readout.app S))
      ι' L l square hinj hinj' (evaluation.app S) (selector.app S)).functor := rfl

end SHIGURE.ConstrainedChanges
end
