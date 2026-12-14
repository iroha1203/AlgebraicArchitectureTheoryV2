import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorShapePresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalCompletionRecordSelector
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictificationExamples

/-! # The original square's cyclic witness under strict shape and presentation comparison -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.EvaluatedDiagramStrictificationExamples
open CategoryTheory CategoryTheory.Limits NativeDecoratedTransport

/-- Retain the independent cyclic witness on the Bool square with two fixed edges used to test
Example 8.13. -/
private abbrev OriginalSquare := OriginalDiagramRecordFiber inclusion fixedSquare squareRecords

/-- Use the original pullback groupoid so the independent comparison loop remains invertible. -/
local instance originalSquareGroupoid : Groupoid OriginalSquare :=
  categoricalPullbackGroupoid (squareRecords ⋙ diagramRestriction inclusion)
    (Functor.fromPUnit (Core.mk fixedSquare))

/-- Read the marked completion of Example 8.13 from the original record to compare shape and
presentation transport. -/
private def originalSquareReadout : OriginalSquare ⥤ DiagramCompletion inclusion fixedSquare :=
  originalDiagramRecordCompletionReader inclusion fixedSquare squareRecords

/-- Select the value of the identity marking at false in the Bool instance of Example 8.13 to test
the witness loop. -/
private def falseSelector : Discrete PUnit.{1} ⥤ Discrete Bool :=
  Functor.fromPUnit (Discrete.mk false)

/-- Pull back the marking evaluation along the false selector to follow the cyclic comparison
through strictification of Example 8.13. -/
private abbrev EvaluatedSquare := CategoricalPullback identificationEvaluation falseSelector

/-- Install the same false-valued witness on the original square record. -/
private def originalSquarePoint : EvaluatedSquare :=
  ⟨(collapseExpandedDiagramRecords inclusion fixedSquare squareRecords).obj plain,
    Discrete.mk PUnit.unit, Iso.refl _⟩

/-- Retain the original nonidentity record arrow with its identical selector. -/
private def originalSquareLoop : originalSquarePoint ⟶ originalSquarePoint :=
  ⟨(collapseExpandedDiagramRecords inclusion fixedSquare squareRecords).map witnessLoop,
    𝟙 _, Subsingleton.elim _ _⟩

/-- Compare the two actual readers with the fixed two-edge restriction. -/
private def squareShapePresentationCell :=
  givenCompletionPublicPresentedRecordsShape inclusion (𝟭 WalkingSpan) inclusion (𝟭 WalkingSpan) (Iso.refl _)
    fixedSquare (CategoryTheory.Equivalence.refl (C := Type)) flip originalSquareReadout

/-- Restore the strict evaluated point on the source of the public record comparison. -/
private def restoreShapePresentationInput
    {J K A : Type*} [Category* J] [Category* K] [Category* A]
    {ι : K ⥤ J} {fixed : K ⥤ A} {R S : OriginalSquare ⥤ DiagramCompletion ι fixed}
    (_cell : R ≅ S) (hinj : Function.Injective ι.obj) :
    EvaluatedSquare ⥤ givenCompletionSelectorDisplay ι fixed identificationEvaluation falseSelector R :=
  (givenCompletionSelectorStrictification ι fixed R hinj identificationEvaluation falseSelector).inverse

/-- Use the original witness as an input to the strict source display. -/
private def strictSquareInput := restoreShapePresentationInput squareShapePresentationCell Function.injective_id

/-- Transport the original record loop to the source of shape and presentation. -/
private def strictSquareInputLoop := strictSquareInput.map originalSquareLoop

/-- Apply the comparison on the strict displays of the two public routes. -/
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

/-- Read the same original loop in the original, unrestricted strict display. -/
private def originalStrictSquareLoop :=
  ((givenCompletionSelectorStrictification inclusion fixedSquare originalSquareReadout
    inclusion_injective identificationEvaluation falseSelector).inverse).map originalSquareLoop

/-- Apply the comparison with exactly the public shape and presentation readers. -/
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

/-- Use the genuine two-edge inclusion for both shape comparisons. -/
private def squareInclusionSquare :
    (𝟭 WalkingSpan) ⋙ inclusion ≅ (𝟭 WalkingSpan) ⋙ inclusion :=
  Iso.refl _

/-- Change the fixed presentation inside the original meaning category. -/
private def squareMeaning := CategoryTheory.Equivalence.refl (C := Type)

/-- Apply public shape restriction to the original strict display. -/
private def squarePublicShape :=
  givenCompletionSelectorShapeRestriction inclusion fixedSquare originalSquareReadout
    (𝟭 WalkingSpan) inclusion (𝟭 WalkingSpan) squareInclusionSquare
    inclusion_injective Function.injective_id identificationEvaluation falseSelector

/-- Follow public shape restriction with the public presentation change. -/
private def squarePublicPresentationOnShape :=
  givenCompletionSelectorPresentation (𝟭 WalkingSpan) ((𝟭 WalkingSpan) ⋙ fixedSquare)
    (givenCompletionRestrictedRecords inclusion fixedSquare originalSquareReadout
      (𝟭 WalkingSpan) inclusion (𝟭 WalkingSpan) squareInclusionSquare)
    squareMeaning (givenCompletionRestrictedPresentationComparison (𝟭 WalkingSpan) fixedSquare squareMeaning flip)
    Function.injective_id identificationEvaluation falseSelector

/-- Apply the public presentation change to the original strict display. -/
private def squarePublicPresentation :=
  givenCompletionSelectorPresentation inclusion fixedSquare originalSquareReadout squareMeaning flip
    inclusion_injective identificationEvaluation falseSelector

/-- Follow the public presentation change with public shape restriction. -/
private def squarePublicShapeOnPresentation :=
  givenCompletionSelectorShapeRestriction inclusion fixedSquare
    (givenCompletionPresentedRecords inclusion fixedSquare originalSquareReadout squareMeaning flip)
    (𝟭 WalkingSpan) inclusion (𝟭 WalkingSpan) squareInclusionSquare
    inclusion_injective Function.injective_id identificationEvaluation falseSelector

/-- Each actual public composite already retains the original nontrivial
witness loop before using the comparison between their displayed targets. -/
theorem strictSquarePublicRoutes_witnessLoop :
    let shapeFirst := (squarePublicShape.functor ⋙ squarePublicPresentationOnShape.functor).map
      originalStrictSquareLoop
    let presentationFirst := (squarePublicPresentation.functor ⋙ squarePublicShapeOnPresentation.functor).map
      originalStrictSquareLoop
    shapeFirst.fst.fst.fst = witnessLoop.fst ∧ presentationFirst.fst.fst.fst = witnessLoop.fst :=
  ⟨rfl, rfl⟩

end SHIGURE.ConstrainedChanges.EvaluatedDiagramStrictificationExamples
end
