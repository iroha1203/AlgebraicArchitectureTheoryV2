import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingShapeRetainedStateSpanFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionStrictPoint

/-! # The same original Γ and its selector under retained-state evaluation -/

universe x hx y hy
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private def retainedAnchorEvaluation : endpoints.obj (.mk anchor.base) ⥤ Discrete Bool :=
  (retainedFixedStateEvaluation (G := endpoints)).app anchor.base

private abbrev AnchorRetainedState := CategoricalPullback retainedAnchorEvaluation anchorSelector

private def originalRetainedState : AnchorRetainedState :=
  ⟨basedOriginalEndpoint, Discrete.mk true, eqToIso (congrArg Discrete.mk (retainedStateValue_true _))⟩

private def flippedRetainedState : AnchorRetainedState :=
  ⟨basedFlippedEndpoint, Discrete.mk true, eqToIso (congrArg Discrete.mk (retainedStateValue_true _))⟩

/-- This is the same original admitted-record comparison, with the same true
selector, now justified by the state that remains in the proper reduct. -/
def originalRetainedStateGamma : originalRetainedState ⟶ flippedRetainedState :=
  ⟨basedOriginalGamma, 𝟙 _, Subsingleton.elim _ _⟩

/-- Forgetting the evaluation reads the same original record arrow. -/
theorem originalRetainedStateGamma_original :
    originalRetainedStateGamma.fst = anchorGamma.fst := rfl

local instance retainedStateAdmittedGroupoid : Groupoid (admitted.obj (.mk anchor.base)) :=
  @Groupoid.ofIsGroupoid
    (admitted.obj (.mk anchor.base)) (Cat.str (admitted.obj (.mk anchor.base)))
    (inferInstanceAs (IsGroupoid
      ((show ObjectProperty (NativeDecoratedTransport.Records
        ((SingletonCompletionSelectorData.data retainedRecords).decoration anchor.base)) from
        retainedAdmitted anchor.base).FullSubcategory)))

private abbrev anchorFixed :=
  diagram ⋙ (meaning.map (anchor.arrow anchor.base).toLoc).toFunctor

private abbrev AnchorDisplay :=
  OriginalDiagramGivenStrictDisplay (𝟭 WalkingParallelPair) anchorFixed (readout.app anchor.base)

private def retainedStateStrictification : AnchorDisplay ≌ endpoints.obj (.mk anchor.base) :=
  originalDiagramGivenStrictification (𝟭 WalkingParallelPair) anchorFixed
    (readout.app anchor.base) Function.injective_id

private def retainedStateStrictEvaluation : AnchorDisplay ⥤ Discrete Bool :=
  retainedStateStrictification.functor ⋙ retainedAnchorEvaluation

private abbrev AnchorRetainedStrict := CategoricalPullback retainedStateStrictEvaluation anchorSelector

private def restoreRetainedState : AnchorRetainedState ⥤ AnchorRetainedStrict :=
  (nativeJointEvaluatedPresentation (S := AnchorDisplay) (C := endpoints.obj (.mk anchor.base))
    retainedStateStrictification retainedAnchorEvaluation anchorSelector).inverse

/-- The exact original admissibility record is restored to the actual new strict display. -/
def stateStrictPositive : sourceFiber jointRetainedStateFamily.2 anchor.base :=
  restoreRetainedState.obj originalRetainedState

/-- Restore the flipped original record with the same retained-state value. -/
def stateStrictFlipped : sourceFiber jointRetainedStateFamily.2 anchor.base :=
  restoreRetainedState.obj flippedRetainedState

/-- Restore the same whole Γ into the actual original native strict family. -/
def stateStrictGamma :
    sourceHom jointRetainedStateFamily.2 anchor.base stateStrictPositive stateStrictFlipped :=
  restoreRetainedState.map originalRetainedStateGamma

/-- Evaluating the retained state does not change the whole original strict-record arrow. -/
theorem stateStrictGamma_original :
    stateStrictGamma.fst.fst = actualStrictSourceGamma.fst.fst := by
  change originalRetainedStateGamma.fst = anchorGamma.fst
  exact originalRetainedStateGamma_original

private abbrev targetStateFiber
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hx,x}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hy,y}}
    (_ : FamilyComparison F G) (S : Coefficients) : Type y :=
  G.obj (.mk S)

private def stateTargetAfterCoefficient
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hx,x}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hy,y}}
    (context : FamilyComparison F G) {S T : Coefficients} (f : S ⟶ T)
    (point : sourceFiber context S) : targetStateFiber context T :=
  (context.app T).obj ((F.map f.toLoc).toFunctor.obj point)

/-- The original true witness reaches the actual proper strict target after nonflat reduction. -/
def stateProperReductionPositive :=
  stateTargetAfterCoefficient jointRetainedStateFamily.2 (anchor.arrow reductionTest) stateStrictPositive

/-- The true selector survives the actual nonflat coefficient and proper context maps. -/
theorem stateProperReductionPositive_witness :
    stateProperReductionPositive.snd = Discrete.mk true := by
  have value : restrictedStateValue reductionTest = stateProperReductionPositive.snd.as :=
    Discrete.eq_of_hom stateProperReductionPositive.iso.hom
  exact congrArg Discrete.mk (value.symm.trans (restrictedStateValue_true _))

/-- The actual proper strict target does not admit the false witness on the same observed state. -/
theorem stateProperReductionRejectsFalse :
    ¬ ∃ x : targetStateFiber jointRetainedStateFamily.2 reductionTest, x.snd = Discrete.mk false := by
  rintro ⟨x, hx⟩
  have value : restrictedStateValue reductionTest = x.snd.as := Discrete.eq_of_hom x.iso.hom
  exact Bool.noConfusion
    ((restrictedStateValue_true _).symm.trans (value.trans (congrArg Discrete.as hx)))

/-- The actual shaped proper target has the retained value even at the nonflat test. -/
theorem stateSpanReduction_witness
    (x : targetStateFiber jointRetainedStateSpanFamily.2 reductionTest) :
    x.snd = Discrete.mk true := by
  have value : restrictedStateValue reductionTest = x.snd.as := Discrete.eq_of_hom x.iso.hom
  exact congrArg Discrete.mk (value.symm.trans (restrictedStateValue_true _))

/-- False is rejected on the actual shaped proper target itself. -/
theorem stateSpanReductionRejectsFalse :
    ¬ ∃ x : targetStateFiber jointRetainedStateSpanFamily.2 reductionTest, x.snd = Discrete.mk false := by
  rintro ⟨x, rejected⟩
  exact Bool.noConfusion
    (congrArg Discrete.as ((stateSpanReduction_witness x).symm.trans rejected))

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
