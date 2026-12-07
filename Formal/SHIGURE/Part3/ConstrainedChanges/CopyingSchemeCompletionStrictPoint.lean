import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionFixturePoint

/-! # The same original Copying witness in the mode’s strict presentation -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport PrimitiveDiagramCoefficientContextExamples
open SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private noncomputable local instance exactAnchorAdmittedGroupoid :
    Groupoid (admitted.obj (.mk anchor.base)) :=
  @Groupoid.ofIsGroupoid
    (admitted.obj (.mk anchor.base))
    (Cat.str (admitted.obj (.mk anchor.base)))
    (inferInstanceAs (IsGroupoid
      ((show ObjectProperty (NativeDecoratedTransport.Records
        ((data retainedRecords).decoration anchor.base)) from
        retainedAdmitted anchor.base).FullSubcategory)))

private abbrev anchorFixed :=
  diagram ⋙ (meaning.map (anchor.arrow anchor.base).toLoc).toFunctor

private abbrev AnchorDisplay :=
  OriginalDiagramGivenStrictDisplay (𝟭 WalkingParallelPair) anchorFixed (readout.app anchor.base)

/-- Use the owning strictification for the actual original dependent endpoint fiber. -/
private def anchorStrictification : AnchorDisplay ≌ endpoints.obj (.mk anchor.base) :=
  originalDiagramGivenStrictification (𝟭 WalkingParallelPair) anchorFixed
    (readout.app anchor.base) Function.injective_id

private def anchorStrictEvaluation : AnchorDisplay ⥤ Discrete Bool :=
  (Equivalence.functor anchorStrictification) ⋙ anchorEvaluation

private abbrev AnchorStrictConditional :=
  CategoricalPullback anchorStrictEvaluation anchorSelector

universe u hu v hv w hw x hx

/-- Restore a point through the actual evaluated presentation with the two categories pinned. -/
private def restoreEvaluatedPoint
    {S : Type u} {C : Type v} {E : Type w} {W : Type x}
    [Category.{hu} S] [Category.{hv} C] [Category.{hw} E] [Category.{hx} W]
    (e : S ≌ C) (evaluation : C ⥤ E) (selector : W ⥤ E)
    (point : CategoricalPullback evaluation selector) :
    CategoricalPullback (e.functor ⋙ evaluation) selector :=
  ((nativeJointEvaluatedPresentation e evaluation selector).inverse).obj point

private def restoredAnchorPoint : AnchorStrictConditional :=
  restoreEvaluatedPoint anchorStrictification anchorEvaluation anchorSelector
    (readAnchorConditional actualSourcePositive)

/-- The same admitted witness is a point of the actual native strict comparison. -/
def actualStrictSourcePositive : sourceFiber jointStrictFamily.2 anchor.base :=
  restoredAnchorPoint

private def restoreEvaluatedComparison
    {S : Type u} {C : Type v} {E : Type w} {W : Type x}
    [Category.{hu} S] [Category.{hv} C] [Category.{hw} E] [Category.{hx} W]
    (e : S ≌ C) (evaluation : C ⥤ E) (selector : W ⥤ E)
    {p q : CategoricalPullback evaluation selector} (f : p ⟶ q) :
    restoreEvaluatedPoint e evaluation selector p ⟶ restoreEvaluatedPoint e evaluation selector q :=
  ((nativeJointEvaluatedPresentation e evaluation selector).inverse).map f

private def restoredFlippedPoint : AnchorStrictConditional :=
  restoreEvaluatedPoint anchorStrictification anchorEvaluation anchorSelector flippedAnchorConditional

/-- The second original fixed mark has its actual strict presentation with the same witness. -/
def actualStrictSourceFlipped : sourceFiber jointStrictFamily.2 anchor.base :=
  restoredFlippedPoint

private def restoredAnchorGamma : restoredAnchorPoint ⟶ restoredFlippedPoint :=
  restoreEvaluatedComparison anchorStrictification anchorEvaluation anchorSelector anchorGamma

/-- Restore the same original nonidentity comparison into the actual strict display of the family. -/
def actualStrictSourceGamma :
    sourceHom jointStrictFamily.2 anchor.base actualStrictSourcePositive actualStrictSourceFlipped :=
  restoredAnchorGamma

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end

/-! # Transport of the same Copying witness in the native and strict families -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport PrimitiveDiagramCoefficientContextExamples
open SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe a ha v hv

private def transportObject
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{ha,a}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    (comparison : FamilyComparison F G) {S T : Coefficients}
    (f : S ⟶ T) (x : F.obj (.mk S)) : G.obj (.mk T) :=
  let coefficient : F.obj (.mk S) ⥤ F.obj (.mk T) := (F.map f.toLoc).toFunctor
  let context : F.obj (.mk T) ⥤ G.obj (.mk T) := comparison.app T
  context.obj (coefficient.obj x)

/-- Actual nonflat copying base change followed by restriction of the original supported context. -/
def actualJointPositive :=
  transportObject jointStrictFamily.1 (anchor.arrow reductionTest) actualSourcePositive

/-- The joint native comparison retains the original accepted witness. -/
theorem actualJointPositive_witness :
    actualJointPositive.snd = Discrete.mk true := rfl

/-- The same admitted H and its witness are transported through the actual native strict family. -/
def actualStrictJointPositive :=
  transportObject jointStrictFamily.2 (anchor.arrow reductionTest) actualStrictSourcePositive

/-- The actual strict family retains the copied relation's admitted value. -/
theorem actualStrictJointPositive_witness :
    actualStrictJointPositive.snd = Discrete.mk true := rfl

private def transportComparison
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{ha,a}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hv,v}}
    (comparison : FamilyComparison F G) {S T : Coefficients}
    (f : S ⟶ T) {x y : F.obj (.mk S)} (γ : x ⟶ y) :
    transportObject comparison f x ⟶ transportObject comparison f y :=
  let coefficient : F.obj (.mk S) ⥤ F.obj (.mk T) := (F.map f.toLoc).toFunctor
  let context : F.obj (.mk T) ⥤ G.obj (.mk T) := comparison.app T
  context.map (coefficient.map γ)

/-- Change coefficients and restrict context on the actual original accepted comparison. -/
def actualJointGamma :=
  transportComparison jointStrictFamily.1 (anchor.arrow reductionTest) actualSourceGamma

/-- Apply the same joint family to its actual restored strict comparison. -/
def actualStrictJointGamma :=
  transportComparison jointStrictFamily.2 (anchor.arrow reductionTest) actualStrictSourceGamma

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
