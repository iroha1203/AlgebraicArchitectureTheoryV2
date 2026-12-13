import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedComparisonFixture
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedQuotientInterpretations
import Formal.SHIGURE.Part3.SemanticChanges.CopyingSharedCarrierIdentity
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingPrimitiveTotalArrows

/-! # Fixed and nonfixed whole comparisons of the same native copying change -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingWholeFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory
open PrimitiveComparisonExamples CopyingPrimitiveExamples CopyingFixedComparisonFixture
open CopyingTheory.FixedExamples

/-- Use the Copying pseudofunctor at the integral base to test Theorem 7.6 comparisons in the total
category. -/
private abbrev row := (CopyingTheory.copyingRows.row (op base)).toPseudoFunctor'

/-- Apply constant realization over the integers to carry the original set model comparisons into
Copying for Theorem 7.6. -/
private abbrev realize := Copying.constantCopyingModelFunctor theory ℤ

/-- Include the chosen theory fiber into the total category to inspect the state maps of Theorem 7.6
comparisons. -/
private abbrev includeFiber := Pseudofunctor.CoGrothendieck.ι row theory

/-- Compose realization and fiber inclusion to transport the original arrow and both comparison
squares together for Theorem 7.6. -/
private def realizeTotal : Model theory ⥤ TotalCategory row :=
  realize ⋙ includeFiber

/-- The real total arrow uses the original collapsing primitive map between
the two existing independent lawful copying models. -/
def wholeArrow : Arrow (TotalCategory row) :=
  realizeTotal.mapArrow.obj (Arrow.mk originalMap)

/-- The whole source comparison flips the variable state and fixes the shared value. -/
def positiveIso : wholeArrow ≅ wholeArrow :=
  realizeTotal.mapArrow.mapIso
    (Arrow.isoMk' originalMap originalMap stateFlip (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using stateFlip_commutes))

/-- The very same arrow admits a lawful comparison that flips the shared value
on both endpoints. -/
def negativeIso : wholeArrow ≅ wholeArrow :=
  realizeTotal.mapArrow.mapIso (Arrow.isoMk' originalMap originalMap PrimitiveGroupoidExamples.swap
    (valueFlip false false) valueFlip_commutes)

/-- Recover both components of the actual fixed comparison. -/
def positiveComparison : TotalComparison row wholeArrow.hom wholeArrow.hom :=
  TotalComparison.ofArrowIso positiveIso

/-- Recover both components of the actual nonfixed comparison. -/
def negativeComparison : TotalComparison row wholeArrow.hom wholeArrow.hom :=
  TotalComparison.ofArrowIso negativeIso

/-- The inclusion's original theory-unit equality does not change any
carrier arrow of the native comparison. -/
private theorem included_carrier {A B : CopyingTheory.Models theory base} (f : A ⟶ B)
    (s : Bool) : (includeFiber.map f).fiber.hom.onSort s = f.hom.onSort s := by
  let C := (CopyingTheory.copyingRows.row (op base)).obj (op theory)
  let p := ((CopyingTheory.copyingRows.row (op base)).map_id (op theory)).symm
  change (f ≫ (eqToHom p).toNatTrans.app B).hom.onSort s = _
  rw [Cat.eqToHom_app _ _ p B]
  let q : B = (pullback (Interpretation.identity theory) base).obj B :=
    congrArg (fun F : C ⟶ C => (Cat.Hom.toFunctor F).obj (show C from B)) p
  change f.hom.onSort s ≫ (eqToHom q).hom.onSort s = _
  have unit : (eqToHom q).hom.onSort s = 𝟙 (B.obj.carrier s) :=
    (FixedCopyingModel.modelEq_onSort (S := theory) (X := base) q s).trans (eqToHom_refl _ _)
  exact (congrArg (fun g => f.hom.onSort s ≫ g) unit).trans (Category.comp_id _)

/-- The whole comparison acts on precisely the existing primitive carrier family. -/
theorem wholeArrow_original_H (s : Bool) :
    wholeArrow.hom.fiber.hom.onSort s = positive.val s :=
  (included_carrier (realize.map originalMap) s).trans (positive_onSort s).symm

/-- The original change remains noninjective on real state sections. -/
theorem wholeArrow_noninjective :
    ¬ Function.Injective ((wholeArrow.hom.fiber.hom.onSort false).val.app
      (op (Over.mk (𝟙 base)))) := by
  rw [wholeArrow_original_H]
  exact positive_state_not_injective

/-- Reading the whole square retains the actual fixed source-state comparison. -/
theorem positiveSource_carrier (s : Bool) :
    positiveComparison.val.source.stateIso.hom.hom.onSort s =
      copiedStateFlip.hom.hom.onSort s := by
  let A := endpoint true true
  let A' := (pullback (Interpretation.identity theory) base).obj A
  have readout := congrArg (fun f : A ⟶ A' => f.hom.onSort s)
    (TotalComparison.ofArrowIso_sourceStateHom (F := row)
      (h := wholeArrow.hom) (h' := wholeArrow.hom) positiveIso)
  exact readout.trans (included_carrier (realize.map stateFlip.hom) s)

/-- Reading the whole square retains the original identity target comparison. -/
theorem positiveTarget_carrier (s : Bool) :
    positiveComparison.val.target.stateIso.hom.hom.onSort s = 𝟙 _ := by
  let B := endpoint false false
  let B' := (pullback (Interpretation.identity theory) base).obj B
  have readout := congrArg (fun f : B ⟶ B' => f.hom.onSort s)
    (TotalComparison.ofArrowIso_targetStateHom (F := row)
      (h := wholeArrow.hom) (h' := wholeArrow.hom) positiveIso)
  have unit := congrArg (fun f : endpoint false false ⟶ endpoint false false => f.hom.onSort s)
    (realize.map_id (model false false))
  exact readout.trans ((included_carrier (realize.map (𝟙 (model false false))) s).trans unit)

/-- The actual positive comparison satisfies the original fixed condition on
both complete native state isomorphisms. -/
theorem positiveComparison_fixesShared :
    HasSharedIdentity valueNames positiveComparison.val.source.stateIso.hom ∧
      HasSharedIdentity valueNames positiveComparison.val.target.stateIso.hom := by
  constructor
  · intro s
    refine ⟨rfl, ?_⟩
    exact (positiveSource_carrier (valueNames.val.onSort s)).trans (copiedStateFlip_fixes s)
  · intro s
    exact ⟨rfl, positiveTarget_carrier (valueNames.val.onSort s)⟩

/-- Both original theory components satisfy the shared quotient triangles. -/
theorem positiveComparison_theoryTriangles :
    PreservesSharedTheoryTriangle positiveComparison.val.source.theoryIso.hom valueNames valueNames ∧
      PreservesSharedTheoryTriangle positiveComparison.val.target.theoryIso.hom valueNames valueNames := by
  change valueNames.val.ambientHom ≫ 𝟙 theory = valueNames.val.ambientHom ∧
    valueNames.val.ambientHom ≫ 𝟙 theory = valueNames.val.ambientHom
  exact ⟨Category.comp_id _, Category.comp_id _⟩

/-- The comparison really changes a variable state component. -/
theorem positiveComparison_changesState :
    positiveComparison.val.source.stateIso.hom.hom.onSort false =
      Copying.constantCarrierMap base Bool.not := by
  rw [positiveSource_carrier]
  change Copying.constantCarrierMap base (fun x : Bool => id (Bool.not x)) = _
  rfl

/-- Evaluating the complete recovered comparison restores the original Arrow isomorphism. -/
theorem positiveComparison_whole : positiveComparison.toArrowIso = positiveIso :=
  TotalComparison.toArrowIso_ofArrowIso positiveIso

/-- The actual negative comparison changes the shared value itself. -/
theorem negativeSource_value :
    negativeComparison.val.source.stateIso.hom.hom.onSort true =
      Copying.constantCarrierMap base Bool.not := by
  let A := endpoint true true
  let A' := (pullback (Interpretation.identity theory) base).obj A
  have readout := congrArg (fun f : A ⟶ A' => f.hom.onSort true)
    (TotalComparison.ofArrowIso_sourceStateHom (F := row)
      (h := wholeArrow.hom) (h' := wholeArrow.hom) negativeIso)
  exact readout.trans (included_carrier (realize.map PrimitiveGroupoidExamples.swap.hom) true)

/-- The negative isomorphism is valid in the ordinary change groupoid but
cannot be a fixed comparison: its shared Bool component sends true to false
on an actual section of the native sheaf. -/
theorem negativeComparison_not_fixed :
    ¬ HasSharedIdentity valueNames negativeComparison.val.source.stateIso.hom := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro fixed
  obtain ⟨p, hp⟩ := fixed PUnit.unit
  change negativeComparison.val.source.stateIso.hom.hom.onSort true = eqToHom p at hp
  have wrong : Copying.constantCarrierMap base Bool.not = 𝟙 (Copying.constantCarrier base Bool) :=
    negativeSource_value.symm.trans (hp.trans (eqToHom_refl _ p))
  have q := congrArg
    (fun z : Copying.constantCarrier base Bool ⟶ Copying.constantCarrier base Bool =>
      z.val.app (op (Over.mk (𝟙 base))) (Copying.nativeState base (Over.mk (𝟙 base)) true)) wrong
  change Copying.nativeState base (Over.mk (𝟙 base)) false =
    Copying.nativeState base (Over.mk (𝟙 base)) true at q
  have bad := congrArg (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance)) q
  change false = true at bad
  cases bad

end SHIGURE.SemanticChanges.NativeCopyingWholeFixedComparisonExamples
