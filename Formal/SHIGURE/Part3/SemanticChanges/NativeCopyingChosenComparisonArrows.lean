import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedChosenComparisonFixture

/-! # The original whole arrow and its comparisons in the chosen Copying row -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open CategoryTheory Opposite CopyingTheory SetTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open PrimitiveComparisonExamples CopyingPrimitiveExamples CopyingFixedComparisonFixture
open CopyingFixedChosenComparisonFixture

private def mappedPositive {C : Type*} [Category* C]
    (F : Model theory ⥤ C) : Arrow.mk (F.map originalMap) ≅ Arrow.mk (F.map originalMap) :=
  F.mapArrow.mapIso
    (Arrow.isoMk' originalMap originalMap stateFlip (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using stateFlip_commutes))

private def mappedNegative {C : Type*} [Category* C]
    (F : Model theory ⥤ C) : Arrow.mk (F.map originalMap) ≅ Arrow.mk (F.map originalMap) :=
  F.mapArrow.mapIso
    (Arrow.isoMk' originalMap originalMap PrimitiveGroupoidExamples.swap
      (valueFlip false false) valueFlip_commutes)

def sourceModel : Models selectedTheory base := realize.obj (model true true)

def targetModel : Models selectedTheory base := realize.obj (model false false)

def source : TotalCategory row := ⟨point, sourceModel⟩

def target : TotalCategory row := ⟨point, targetModel⟩

theorem sourceReduct : HasFixedReduct chosen names valueData source := sourceFixed

theorem targetReduct : HasFixedReduct chosen names valueData target := targetFixed

def originalNativeMap : sourceModel ⟶ targetModel := realize.map originalMap

def positiveNativeSource : sourceModel ⟶ sourceModel := realize.map stateFlip.hom

def positiveNativeTarget : targetModel ⟶ targetModel := realize.map (𝟙 (model false false))

def negativeNativeSource : sourceModel ⟶ sourceModel :=
  realize.map PrimitiveGroupoidExamples.swap.hom

/-- The original selected native H in the actual total arrow category. -/
def wholeHom : source ⟶ target := includeFiber.map originalNativeMap

/-- Compare the chosen total arrow by the original state-only flip. -/
def positiveIso : Arrow.mk wholeHom ≅ Arrow.mk wholeHom := mappedPositive realizeTotal

/-- Compare that same total arrow by the original two-ended value flip. -/
def negativeIso : Arrow.mk wholeHom ≅ Arrow.mk wholeHom := mappedNegative realizeTotal

abbrev pullId := (ctx.property.representative (𝟙 point)).restrictedInterpretation

abbrev sourcePullback : Models selectedTheory base := (pullback pullId base).obj sourceModel

abbrev targetPullback : Models selectedTheory base := (pullback pullId base).obj targetModel

theorem positiveIso_source_state :
    (show sourceModel ⟶ sourcePullback from positiveIso.hom.left.fiber) =
    (includeFiber.map positiveNativeSource).fiber := rfl

theorem positiveIso_target_state :
    (show targetModel ⟶ targetPullback from positiveIso.hom.right.fiber) =
    (includeFiber.map positiveNativeTarget).fiber := rfl

theorem negativeIso_source_state :
    (show sourceModel ⟶ sourcePullback from negativeIso.hom.left.fiber) =
    (includeFiber.map negativeNativeSource).fiber := rfl

theorem positiveIso_source_base : positiveIso.hom.left.base = 𝟙 point := rfl

theorem positiveIso_target_base : positiveIso.hom.right.base = 𝟙 point := rfl

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
