import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedChosenComparisonFixture

/-! # The original whole arrow and its comparisons in the chosen Copying row -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open CategoryTheory Opposite CopyingTheory SetTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open PrimitiveComparisonExamples CopyingPrimitiveExamples CopyingFixedComparisonFixture
open CopyingFixedChosenComparisonFixture

/-- Map the commuting state flip with identity target through any realization functor for the
positive comparison in Theorem 7.6. -/
private def mappedPositive {C : Type*} [Category* C]
    (F : Model theory ⥤ C) : Arrow.mk (F.map originalMap) ≅ Arrow.mk (F.map originalMap) :=
  F.mapArrow.mapIso
    (Arrow.isoMk' originalMap originalMap stateFlip (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using stateFlip_commutes))

/-- Map the commuting swap and value flip through the same realization functor to test failure of
the fixed condition in Theorem 7.6. -/
private def mappedNegative {C : Type*} [Category* C]
    (F : Model theory ⥤ C) : Arrow.mk (F.map originalMap) ≅ Arrow.mk (F.map originalMap) :=
  F.mapArrow.mapIso
    (Arrow.isoMk' originalMap originalMap PrimitiveGroupoidExamples.swap
      (valueFlip false false) valueFlip_commutes)

/-- The source in the copying example of Construction 7.5 realizes the Boolean model with full
relation and partial domain. -/
def sourceModel : Models selectedTheory base := realize.obj (model true true)

/-- The target in the copying example of Construction 7.5 realizes the Boolean model whose relation
and partial domain require a false first input. -/
def targetModel : Models selectedTheory base := realize.obj (model false false)

/-- In this instance of Setup 7.1, the unique index and the realized source form the left
endpoint. -/
def source : TotalCategory row := ⟨point, sourceModel⟩

/-- In this instance of Setup 7.1, the same index and the realized target form the right
endpoint. -/
def target : TotalCategory row := ⟨point, targetModel⟩

/-- The source meets the shared reduct condition of Construction 7.5 by `sourceFixed` in the full
context. -/
theorem sourceReduct : HasFixedReduct chosen names valueData source := sourceFixed

/-- The target meets the same shared reduct condition of Construction 7.5 by `targetFixed` in the
full context. -/
theorem targetReduct : HasFixedReduct chosen names valueData target := targetFixed

/-- Realize the Boolean state collapse `originalMap` as the fiber map underlying the change in
Construction 7.4. -/
def originalNativeMap : sourceModel ⟶ targetModel := realize.map originalMap

/-- For the first example of Construction 7.4, realize `stateFlip` at the source to fix the shared
value. -/
def positiveNativeSource : sourceModel ⟶ sourceModel := realize.map stateFlip.hom

/-- For the first example of Construction 7.4, the target can use the identity because `stateFlip`
leaves `originalMap` unchanged. -/
def positiveNativeTarget : targetModel ⟶ targetModel := realize.map (𝟙 (model false false))

/-- The second example of Construction 7.4 uses the simultaneous swap at the source, changing the
shared value of Construction 7.5. -/
def negativeNativeSource : sourceModel ⟶ sourceModel :=
  realize.map PrimitiveGroupoidExamples.swap.hom

/-- The original selected native H in the actual total arrow category. -/
def wholeHom : source ⟶ target := includeFiber.map originalNativeMap

/-- Compare the chosen total arrow by the original state-only flip. -/
def positiveIso : Arrow.mk wholeHom ≅ Arrow.mk wholeHom := mappedPositive realizeTotal

/-- Compare that same total arrow by the original two-ended value flip. -/
def negativeIso : Arrow.mk wholeHom ≅ Arrow.mk wholeHom := mappedNegative realizeTotal

/-- Restrict the chosen representative of the identity at `point` as in Setup 7.1 to type the state
maps of the comparisons. -/
abbrev pullId := (ctx.property.representative (𝟙 point)).restrictedInterpretation

/-- By the convention of Setup 7.1, both source state maps land in the pullback of the source along
the chosen identity. -/
abbrev sourcePullback : Models selectedTheory base := (pullback pullId base).obj sourceModel

/-- By the convention of Setup 7.1, the target state map lands in the pullback of the target along
the chosen identity. -/
abbrev targetPullback : Models selectedTheory base := (pullback pullId base).obj targetModel

/-- For the comparison induced by `stateFlip_commutes`, the source state map of Theorem 7.6 is the
image of the realized state flip under fiber inclusion. -/
theorem positiveIso_source_state :
    (show sourceModel ⟶ sourcePullback from positiveIso.hom.left.fiber) =
    (includeFiber.map positiveNativeSource).fiber := rfl

/-- For the comparison induced by `stateFlip_commutes`, the target state map of Theorem 7.6 comes
from the realized identity under fiber inclusion. -/
theorem positiveIso_target_state :
    (show targetModel ⟶ targetPullback from positiveIso.hom.right.fiber) =
    (includeFiber.map positiveNativeTarget).fiber := rfl

/-- For the comparison induced by `valueFlip_commutes`, the source state map of Theorem 7.6 comes
from the realized simultaneous swap under fiber inclusion. -/
theorem negativeIso_source_state :
    (show sourceModel ⟶ sourcePullback from negativeIso.hom.left.fiber) =
    (includeFiber.map negativeNativeSource).fiber := rfl

/-- Fiber inclusion places the source leg of the state flip square over the identity theory map in
Theorem 7.6. -/
theorem positiveIso_source_base : positiveIso.hom.left.base = 𝟙 point := rfl

/-- Fiber inclusion places the target leg of the state flip square over the identity theory map in
Theorem 7.6. -/
theorem positiveIso_target_base : positiveIso.hom.right.base = 𝟙 point := rfl

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
