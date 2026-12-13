import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionShapeExample

/-! # The same original Copying witness and Γ in the restricted strict display -/

universe a ha v hv
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- For Theorem 8.12, step 5, the unitors identify restriction before and after the identity
inclusions used by the strict span reader. -/
private def spanFixedShapeSquare :
    spanShape ⋙ 𝟭 WalkingParallelPair ≅ (𝟭 WalkingSpan) ⋙ spanShape :=
  Functor.rightUnitor spanShape ≪≫ (Functor.leftUnitor spanShape).symm

/-- Use the original admitted record groupoid of the restricted Copying span. -/
local instance spanAdmittedIsGroupoid (S : Coefficients) : IsGroupoid (admitted.obj (.mk S)) :=
  inferInstanceAs (IsGroupoid
    ((show ObjectProperty (NativeDecoratedTransport.Records
      ((data retainedRecords).decoration S)) from retainedAdmitted S).FullSubcategory))

/-- At the base test, restrict each admitted parallel pair along both span branches to inspect its
edges and comparisons in Theorem 8.12, step 5. -/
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

/-- Keep the original admitted records with their strictly fixed span completions at the base test
as prescribed after Theorem 8.12. -/
private abbrev spanDisplay :=
  originalBasedShapeStrictDisplay anchor meaning (𝟭 WalkingParallelPair) diagram
    admitted readout (𝟭 WalkingSpan) spanShape spanShape spanFixedShapeSquare anchor.base

/-- Use injectivity of the span's identity inclusion to recover the based endpoint fiber from its
strict display after Theorem 8.12. -/
private def spanStrictification : (spanDisplay : Type _) ≌ endpoints.obj (.mk anchor.base) :=
  originalBasedShapeGivenStrictification anchor meaning (𝟭 WalkingParallelPair) diagram
    admitted readout (𝟭 WalkingSpan) spanShape spanShape spanFixedShapeSquare
    Function.injective_id anchor.base

/-- Pull the copied relation evaluation back through span strictification so (8.1) still reads the
original record. -/
private def spanStrictEvaluation : (spanDisplay : Type _) ⥤ Discrete Bool :=
  (Equivalence.functor spanStrictification) ⋙ anchorEvaluation

/-- Match the strict span's relation value with the discrete Boolean selector at the base test to
form the pullback in (8.1). -/
private abbrev SpanStrictAnchor := CategoricalPullback spanStrictEvaluation anchorSelector

/-- Use the inverse equivalence of evaluated displays after Theorem 8.12 to restore selected records
into the fully fixed span. -/
private def spanRestoration : AnchorConditional ⥤ SpanStrictAnchor :=
  (nativeJointEvaluatedPresentation
    (S := (spanDisplay : Type _)) (C := endpoints.obj (.mk anchor.base))
    spanStrictification anchorEvaluation anchorSelector).inverse

/-- Restore the admitted endpoint with the true relation witness of (8.1) to supply the source of
the strict span comparison. -/
private def spanRestoredPositive : SpanStrictAnchor :=
  spanRestoration.obj (readAnchorConditional actualSourcePositive)

/-- Restore the endpoint marked by the inverse flip with its true witness of (8.1) as the target of
the strict span comparison. -/
private def spanRestoredFlipped : SpanStrictAnchor :=
  spanRestoration.obj flippedAnchorConditional

/-- Map the accepted comparison of (8.2) through span restoration to test preservation of its
Boolean selector arrow. -/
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

/-- Apply the given coefficient map before the context comparison to test the strict span arrow in
Theorem 8.12, step 5. -/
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

/-- Expose the strict span fiber at the base as the pullback in (8.1) so the rejection test can
inspect its selector. -/
private def readStrictSpanAnchor (x : sourceFiber jointSpanFamily.2 anchor.base) : SpanStrictAnchor := x

/-- Use the forward evaluated equivalence after Theorem 8.12 to recover the original selection from
a strictly fixed span. -/
private def spanEvaluation : SpanStrictAnchor ⥤ AnchorConditional :=
  (nativeJointEvaluatedPresentation
    (S := (spanDisplay : Type _)) (C := endpoints.obj (.mk anchor.base))
    spanStrictification anchorEvaluation anchorSelector).functor

/-- Evaluate a strict span point at the base to reduce the false-witness test in (8.1) to the
original admitted endpoint. -/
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
