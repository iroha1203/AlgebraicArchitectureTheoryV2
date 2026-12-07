import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionShapeExample

/-! # The same original Copying witness and Γ in the restricted strict display -/

universe a ha v hv
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private def spanFixedShapeSquare :
    spanShape ⋙ 𝟭 WalkingParallelPair ≅ (𝟭 WalkingSpan) ⋙ spanShape :=
  Functor.rightUnitor spanShape ≪≫ (Functor.leftUnitor spanShape).symm

/-- Use the original admitted record groupoid of the restricted Copying span. -/
local instance spanAdmittedIsGroupoid (S : Coefficients) : IsGroupoid (admitted.obj (.mk S)) :=
  inferInstanceAs (IsGroupoid
    ((show ObjectProperty (NativeDecoratedTransport.Records
      ((data retainedRecords).decoration S)) from retainedAdmitted S).FullSubcategory))

private def spanReader :=
  originalBasedShapeCompletionReader anchor meaning (𝟭 WalkingParallelPair) diagram
    admitted readout (𝟭 WalkingSpan) spanShape spanShape spanFixedShapeSquare anchor.base

/-- The actual restricted reader keeps the left original noninvertible copying edge. -/
theorem spanReader_left :
    ((spanReader.obj basedOriginalEndpoint).fst.of).map WalkingSpan.Hom.fst =
      ((readout.app anchor.base).obj basedOriginalEndpoint.fst).of.map WalkingParallelPairHom.left :=
  rfl

/-- The original Γ restricts as its whole natural isomorphism on the same span. -/
theorem spanReader_comparison :
    (spanReader.map basedOriginalGamma).fst.iso =
      Functor.isoWhiskerLeft spanShape ((readout.app anchor.base).map basedOriginalGamma.fst).iso :=
  rfl

private abbrev spanDisplay :=
  originalBasedShapeStrictDisplay anchor meaning (𝟭 WalkingParallelPair) diagram
    admitted readout (𝟭 WalkingSpan) spanShape spanShape spanFixedShapeSquare anchor.base

private def spanStrictification : (spanDisplay : Type _) ≌ endpoints.obj (.mk anchor.base) :=
  originalBasedShapeGivenStrictification anchor meaning (𝟭 WalkingParallelPair) diagram
    admitted readout (𝟭 WalkingSpan) spanShape spanShape spanFixedShapeSquare
    Function.injective_id anchor.base

private def spanStrictEvaluation : (spanDisplay : Type _) ⥤ Discrete Bool :=
  (Equivalence.functor spanStrictification) ⋙ anchorEvaluation

private abbrev SpanStrictAnchor := CategoricalPullback spanStrictEvaluation anchorSelector

private def spanRestoration : AnchorConditional ⥤ SpanStrictAnchor :=
  (nativeJointEvaluatedPresentation
    (S := (spanDisplay : Type _)) (C := endpoints.obj (.mk anchor.base))
    spanStrictification anchorEvaluation anchorSelector).inverse

private def spanRestoredPositive : SpanStrictAnchor :=
  spanRestoration.obj (readAnchorConditional actualSourcePositive)

private def spanRestoredFlipped : SpanStrictAnchor :=
  spanRestoration.obj flippedAnchorConditional

private def spanRestoredGamma : spanRestoredPositive ⟶ spanRestoredFlipped :=
  spanRestoration.map anchorGamma

/-- The true original witness is in the actual restricted strict display. -/
def spanStrictPositive : sourceFiber jointSpanFamily.2 anchor.base :=
  spanRestoredPositive

/-- The second original alpha retains the same true witness in the same strict family. -/
def spanStrictFlipped : sourceFiber jointSpanFamily.2 anchor.base :=
  spanRestoredFlipped

/-- The exact original Γ restores to the actual restricted strict family. -/
def spanStrictGamma : sourceHom jointSpanFamily.2 anchor.base spanStrictPositive spanStrictFlipped :=
  spanRestoredGamma

/-- Strict shape restoration retains the same selector arrow. -/
theorem spanRestoredGamma_witness : spanRestoredGamma.snd = 𝟙 (Discrete.mk true) :=
  rfl

private def spanTransportComparison
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{ha,a}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    (context : FamilyComparison F G) {S T : Coefficients} (f : S ⟶ T)
    {x y : F.obj (.mk S)} (gamma : x ⟶ y) :
    (context.app T).obj ((F.map f.toLoc).toFunctor.obj x) ⟶
      (context.app T).obj ((F.map f.toLoc).toFunctor.obj y) :=
  (context.app T).map ((F.map f.toLoc).toFunctor.map gamma)

/-- Apply the actual nonflat coefficient and proper-context maps to the
same comparison in the actual restricted strict family. -/
def actualStrictSpanGamma :=
  spanTransportComparison jointSpanFamily.2 (anchor.arrow reductionTest)
    (x := spanStrictPositive) (y := spanStrictFlipped) spanStrictGamma

private def readStrictSpanAnchor (x : sourceFiber jointSpanFamily.2 anchor.base) : SpanStrictAnchor := x

private def spanEvaluation : SpanStrictAnchor ⥤ AnchorConditional :=
  (nativeJointEvaluatedPresentation
    (S := (spanDisplay : Type _)) (C := endpoints.obj (.mk anchor.base))
    spanStrictification anchorEvaluation anchorSelector).functor

private def originalOfStrictSpan (x : sourceFiber jointSpanFamily.2 anchor.base) :
    sourceFiber jointStrictFamily.1 anchor.base :=
  spanEvaluation.obj (readStrictSpanAnchor x)

/-- The same original admitted record still rejects the false witness in the
actual restricted strict display. -/
theorem spanStrictNegative :
    ¬ ∃ x : sourceFiber jointSpanFamily.2 anchor.base,
      (readAnchorConditional (originalOfStrictSpan x)).fst = basedOriginalEndpoint ∧
        (readStrictSpanAnchor x).snd = Discrete.mk false := by
  rintro ⟨x, same, rejected⟩
  exact actualSourceNegative ⟨originalOfStrictSpan x, same, rejected⟩

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
