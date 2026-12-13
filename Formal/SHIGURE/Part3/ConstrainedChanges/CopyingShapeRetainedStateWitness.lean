import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingShapeRetainedStateSpanFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionStrictPoint

/-! # The same original Γ and its selector under retained-state evaluation -/

universe x hx y hy
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- At the base test, evaluate existence of a section of the retained state sheaf on each endpoint
for Construction 8.8. -/
private def retainedAnchorEvaluation : endpoints.obj (.mk anchor.base) ⥤ Discrete Bool :=
  (retainedFixedStateEvaluation (G := endpoints)).app anchor.base

/-- Use the Boolean selector in (8.1) to record a witness for the retained state observation at the
base. -/
private abbrev AnchorRetainedState := CategoricalPullback retainedAnchorEvaluation anchorSelector

/-- A section of the original state sheaf supplies the true witness in (8.1) for the endpoint with
its original identification. -/
private def originalRetainedState : AnchorRetainedState :=
  ⟨basedOriginalEndpoint, Discrete.mk true, eqToIso (congrArg Discrete.mk (retainedStateValue_true _))⟩

/-- Use the retained state section again with the flipped identification to give the target of the
selected comparison in (8.1). -/
private def flippedRetainedState : AnchorRetainedState :=
  ⟨basedFlippedEndpoint, Discrete.mk true, eqToIso (congrArg Discrete.mk (retainedStateValue_true _))⟩

/-- This is the same original admitted-record comparison, with the same true
selector, now justified by the state that remains in the proper reduct. -/
def originalRetainedStateGamma : originalRetainedState ⟶ flippedRetainedState :=
  ⟨basedOriginalGamma, 𝟙 _, Subsingleton.elim _ _⟩

/-- Forgetting the evaluation reads the same original record arrow. -/
theorem originalRetainedStateGamma_original :
    originalRetainedStateGamma.fst = anchorGamma.fst := rfl

/-- Equip the admitted fiber with inverses from the full subcategory of decorated records for the
state example after Theorem 8.12. -/
local instance retainedStateAdmittedGroupoid : Groupoid (admitted.obj (.mk anchor.base)) :=
  @Groupoid.ofIsGroupoid
    (admitted.obj (.mk anchor.base)) (Cat.str (admitted.obj (.mk anchor.base)))
    (inferInstanceAs (IsGroupoid
      ((show ObjectProperty (NativeDecoratedTransport.Records
        ((SingletonCompletionSelectorData.data retainedRecords).decoration anchor.base)) from
        retainedAdmitted anchor.base).FullSubcategory)))

/-- Use the base structure arrow of Theorem 8.12, step 5, to fix the same transported pair for the
retained state test. -/
private abbrev anchorFixed :=
  diagram ⋙ (meaning.map (anchor.arrow anchor.base).toLoc).toFunctor

/-- Keep the admitted base record beside a strict realization of the full parallel pair for state
evaluation after Theorem 8.12. -/
private abbrev AnchorDisplay :=
  OriginalDiagramGivenStrictDisplay (𝟭 WalkingParallelPair) anchorFixed (readout.app anchor.base)

/-- The identity inclusion is injective on vertices, giving the strictification equivalence used
before state evaluation in Theorem 8.12, step 4. -/
private def retainedStateStrictification : AnchorDisplay ≌ endpoints.obj (.mk anchor.base) :=
  originalDiagramGivenStrictification (𝟭 WalkingParallelPair) anchorFixed
    (readout.app anchor.base) Function.injective_id

/-- Compose strictification with the base observation of state sections to evaluate the retained
record as in Construction 8.8. -/
private def retainedStateStrictEvaluation : AnchorDisplay ⥤ Discrete Bool :=
  retainedStateStrictification.functor ⋙ retainedAnchorEvaluation

/-- Match the strict state observation to its discrete Boolean witness in (8.1) to receive the two
restored identifications. -/
private abbrev AnchorRetainedStrict := CategoricalPullback retainedStateStrictEvaluation anchorSelector

/-- Use the inverse equivalence on (8.1) induced by strictification to restore both state witnesses
and their comparison. -/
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

/-- Read the codomain family of the given context comparison at a coefficient test to check target
witnesses after Theorem 8.12. -/
private abbrev targetStateFiber
    {F : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hx,x}}
    {G : Pseudofunctor (LocallyDiscrete Coefficients) Cat.{hy,y}}
    (_ : FamilyComparison F G) (S : Coefficients) : Type y :=
  G.obj (.mk S)

/-- Apply the coefficient arrow before context restriction to test the retained state after
reduction modulo two in Theorem 8.12, step 5. -/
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
