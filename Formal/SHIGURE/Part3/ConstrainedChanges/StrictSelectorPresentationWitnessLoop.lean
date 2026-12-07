import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionStrictSelectorShapePasting
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalCompletionRecordSelector

/-! # The original square's cyclic witness under strict shape and presentation comparison -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.EvaluatedDiagramStrictificationExamples
open CategoryTheory CategoryTheory.Limits NativeDecoratedTransport

private abbrev OriginalSquare := OriginalDiagramRecordFiber inclusion fixedSquare squareRecords

local instance originalSquareGroupoid : Groupoid OriginalSquare :=
  categoricalPullbackGroupoid (squareRecords ⋙ diagramRestriction inclusion)
    (Functor.fromPUnit (Core.mk fixedSquare))

private def originalSquareReadout : OriginalSquare ⥤ DiagramCompletion inclusion fixedSquare :=
  originalDiagramRecordCompletionReader inclusion fixedSquare squareRecords

private def falseSelector : Discrete PUnit.{1} ⥤ Discrete Bool :=
  Functor.fromPUnit (Discrete.mk false)

private abbrev EvaluatedSquare := CategoricalPullback identificationEvaluation falseSelector

private def originalSquarePoint : EvaluatedSquare :=
  ⟨(collapseExpandedDiagramRecords inclusion fixedSquare squareRecords).obj plain,
    Discrete.mk PUnit.unit, Iso.refl _⟩

private def originalSquareLoop : originalSquarePoint ⟶ originalSquarePoint :=
  ⟨(collapseExpandedDiagramRecords inclusion fixedSquare squareRecords).map witnessLoop,
    𝟙 _, Subsingleton.elim _ _⟩

private def squareShapePresentationCell :=
  givenCompletionPresentedRecords_shape inclusion fixedSquare originalSquareReadout
    (CategoryTheory.Equivalence.refl (C := Type)) flip (𝟭 WalkingSpan) inclusion (𝟭 WalkingSpan) (Iso.refl _)

private def restoreShapePresentationInput
    {J K A : Type*} [Category* J] [Category* K] [Category* A]
    {ι : K ⥤ J} {fixed : K ⥤ A} {R S : OriginalSquare ⥤ DiagramCompletion ι fixed}
    (_cell : R ≅ S) (hinj : Function.Injective ι.obj) :
    EvaluatedSquare ⥤ givenCompletionSelectorDisplay ι fixed identificationEvaluation falseSelector R :=
  (givenCompletionSelectorStrictification ι fixed R hinj identificationEvaluation falseSelector).inverse

private def strictSquareInput := restoreShapePresentationInput squareShapePresentationCell Function.injective_id

private def strictSquareInputLoop := strictSquareInput.map originalSquareLoop

private def strictSquareShapePresentation :=
  givenCompletionStrictSelectorShapePresentation inclusion fixedSquare originalSquareReadout
    identificationEvaluation falseSelector (𝟭 WalkingSpan) inclusion (𝟭 WalkingSpan) (Iso.refl _)
    (CategoryTheory.Equivalence.refl (C := Type)) flip

/-- Shape restriction to the two actual fixed edges and the nonidentity
fixed comparison preserve the original independent cyclic witness arrow. -/
theorem strictSquareShapePresentation_witnessLoop :
    (strictSquareShapePresentation.map strictSquareInputLoop).fst.fst.fst = witnessLoop.fst := rfl

/-- The witness is still nonidentity on the other strict display even
though the completion alone forgets the original witness loop. -/
theorem strictSquareShapePresentation_witnessLoop_nonidentity :
    strictSquareShapePresentation.map strictSquareInputLoop ≠ 𝟙 _ := by
  intro same
  have h := congrArg (fun f => Multiplicative.toAdd f.fst.fst.fst) same
  change (1 : ZMod 2) = 0 at h
  exact one_ne_zero h

private def originalStrictSquareLoop :=
  ((givenCompletionSelectorStrictification inclusion fixedSquare originalSquareReadout
    inclusion_injective identificationEvaluation falseSelector).inverse).map originalSquareLoop

private def strictSquareShapePresentationPasting :=
  givenCompletionStrictSelectorShapePresentationPasting inclusion fixedSquare originalSquareReadout
    (𝟭 WalkingSpan) inclusion (𝟭 WalkingSpan) (Iso.refl _)
    (CategoryTheory.Equivalence.refl (C := Type)) flip inclusion_injective Function.injective_id
    identificationEvaluation falseSelector

/-- The actual shape/meaning modification is natural on the same independent
nonidentity witness loop in the original strict selector display. -/
theorem strictSquareShapePresentationPasting_witnessLoop :
    type_of% (CategoryTheory.NatTrans.naturality
      strictSquareShapePresentationPasting.hom originalStrictSquareLoop) :=
  CategoryTheory.NatTrans.naturality strictSquareShapePresentationPasting.hom originalStrictSquareLoop

end SHIGURE.ConstrainedChanges.EvaluatedDiagramStrictificationExamples
end
