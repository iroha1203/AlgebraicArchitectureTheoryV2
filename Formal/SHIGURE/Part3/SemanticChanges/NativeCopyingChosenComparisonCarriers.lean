import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChosenComparisonArrows

/-! # Reading the original carrier arrows of the chosen total comparisons -/

universe u v j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory
open CopyingFixedChosenComparisonFixture CopyingFixedComparisonFixture CopyingPrimitiveExamples

/-- Expose the identity transport contributed by strict fiber inclusion when computing the state
component in Setting 7.1. -/
private theorem strictIncludeFiber_state {J : Type j} [Category.{h} J] (F : Jᵒᵖ ⥤ Cat.{v,u})
    (i : J) {A B : F.obj (op i)} (f : A ⟶ B) :
    ((Pseudofunctor.CoGrothendieck.ι F.toPseudoFunctor' i).map f).fiber =
      f ≫ eqToHom (congrArg (fun G : F.obj (op i) ⟶ F.obj (op i) => G.toFunctor.obj B)
        (F.map_id (op i)).symm) := by
  let p := (F.map_id (op i)).symm
  change f ≫ (eqToHom p).toNatTrans.app B = _
  rw [Cat.eqToHom_app _ _ p B]

/-- For the selected Copying theory, remove the unit transport on each sort to read the original
carrier maps in Theorem 7.6. -/
private theorem includedCarrier {A B : Models selectedTheory base} (f : A ⟶ B)
    (s : selectedTheory.signature.SortType) :
    (includeFiber.map f).fiber.hom.onSort s = f.hom.onSort s := by
  let C := (chosen.copyingModels ctx (op base)).obj (op point)
  let p := ((chosen.copyingModels ctx (op base)).map_id (op point)).symm
  let B' : Models selectedTheory base := (pullback pullId base).obj B
  let q : B = B' := congrArg (fun F : C ⟶ C => F.toFunctor.obj (show C from B)) p
  have same : (includeFiber.map f).fiber = (f ≫ eqToHom q : A ⟶ B') :=
    strictIncludeFiber_state (chosen.copyingModels ctx (op base)) point f
  have normalized := congrArg (fun g : A ⟶ B' => g.hom.onSort s) same
  have unit : (eqToHom q).hom.onSort s = 𝟙 (B.obj.carrier s) :=
    (FixedCopyingModel.modelEq_onSort (S := selectedTheory) (X := base) q s).trans (eqToHom_refl _ _)
  exact normalized.trans ((congrArg (fun g => f.hom.onSort s ≫ g) unit).trans (Category.comp_id _))

/-- The chosen arrow has each original carrier component of H. -/
theorem originalH (s : selectedTheory.signature.SortType) :
    wholeHom.fiber.hom.onSort s = positive.val s.val :=
  (includedCarrier originalNativeMap s).trans (positive_onSort s.val).symm

/-- The chosen arrow still collapses distinct original state sections. -/
theorem originalH_noninjective :
    ¬ Function.Injective ((wholeHom.fiber.hom.onSort ⟨false, Set.mem_univ _⟩).val.app
      (op (Over.mk (𝟙 base)))) := by
  rw [originalH]
  exact positive_state_not_injective

/-- Extract the theory and state comparisons of Theorem 7.6 from the commuting square induced by the
state flip. -/
def positiveData : TotalComparison row wholeHom wholeHom :=
  TotalComparison.ofArrowIso (F := row) (h := wholeHom) (h' := wholeHom) positiveIso

/-- For the example of Theorem 7.6, extract the comparison given by `valueFlip_commutes` to test the
shared value condition of Construction 7.5. -/
def negativeData : TotalComparison row wholeHom wholeHom :=
  TotalComparison.ofArrowIso (F := row) (h := wholeHom) (h' := wholeHom) negativeIso

/-- In the state flip example for Theorem 7.6, `includedCarrier` removes the unit transport and
recovers the copied source flip on each selected sort. -/
theorem positiveSource (s : selectedTheory.signature.SortType) :
    positiveData.val.source.stateIso.hom.hom.onSort s =
      copiedStateFlip.hom.hom.onSort s.val := by
  have same : positiveData.val.source.stateIso.hom = (includeFiber.map positiveNativeSource).fiber :=
    (TotalComparison.ofArrowIso_sourceStateHom (F := row)
      (h := wholeHom) (h' := wholeHom) positiveIso).trans positiveIso_source_state
  exact (congrArg (fun f : sourceModel ⟶ sourcePullback => f.hom.onSort s) same).trans
    (includedCarrier positiveNativeSource s)

/-- In the state flip example for Theorem 7.6, fiber inclusion preserves carrier maps and
realization preserves the target identity. -/
theorem positiveTarget (s : selectedTheory.signature.SortType) :
    positiveData.val.target.stateIso.hom.hom.onSort s = 𝟙 _ := by
  have same : positiveData.val.target.stateIso.hom = (includeFiber.map positiveNativeTarget).fiber :=
    (TotalComparison.ofArrowIso_targetStateHom (F := row)
      (h := wholeHom) (h' := wholeHom) positiveIso).trans positiveIso_target_state
  have unit := congrArg (fun f : targetModel ⟶ targetModel => f.hom.onSort s)
    (realize.map_id (PrimitiveComparisonExamples.model false false))
  exact (congrArg (fun f : targetModel ⟶ targetPullback => f.hom.onSort s) same).trans
    ((includedCarrier positiveNativeTarget s).trans unit)

/-- For the simultaneous swap, `includedCarrier` recovers Boolean negation on the source value,
testing the identity condition of Construction 7.5. -/
theorem negativeSource :
    negativeData.val.source.stateIso.hom.hom.onSort valueSort =
      Copying.constantCarrierMap base Bool.not := by
  have same : negativeData.val.source.stateIso.hom = (includeFiber.map negativeNativeSource).fiber :=
    (TotalComparison.ofArrowIso_sourceStateHom (F := row)
      (h := wholeHom) (h' := wholeHom) negativeIso).trans negativeIso_source_state
  exact (congrArg (fun f : sourceModel ⟶ sourcePullback => f.hom.onSort valueSort) same).trans
    (includedCarrier negativeNativeSource valueSort)

/-- The source theory component recovered in Theorem 7.6 is the identity because
`positiveIso_source_base` places the source map in the chosen fiber. -/
theorem positiveSourceTheory :
    positiveData.val.source.theoryIso.hom = 𝟙 point :=
  positiveIso_source_base

/-- The target theory component recovered in Theorem 7.6 is the identity because
`positiveIso_target_base` places the target map in the chosen fiber. -/
theorem positiveTargetTheory :
    positiveData.val.target.theoryIso.hom = 𝟙 point :=
  positiveIso_target_base

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
