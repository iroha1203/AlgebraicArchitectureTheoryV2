import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

/-! # The original noninjective chosen arrow in the actual fixed Copying groupoid -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open CopyingPrimitiveExamples CopyingFixedChosenComparisonFixture

/-- The identity theory index and unchanged value component put the original noninjective arrow in
the fixed groupoid of Construction 7.4. -/
private theorem originalFixed : FixedHorizontal chosen names wholeHom := by
  refine ⟨SharedTheoryArrow.id chosen names point, ?_⟩
  intro s
  exact ⟨rfl, (originalH ((names point).val.onSort s)).trans positive_fixes_value⟩

/-- The original noninjective arrow has both fixed native endpoint reducts
and the required shared identities on its horizontal map. -/
def fixedOriginal : FixedArrow chosen names valueData :=
  ⟨Arrow.mk wholeHom, sourceReduct, targetReduct, originalFixed⟩

/-- The actual, chosen original noninjective arrow has primitive fixed data. -/
def fixedOriginalRaw : FixedRawChange chosen names valueData :=
  (fixedRawArrowEquiv (D := chosen) (names := names) (data := valueData)).symm fixedOriginal

/-- Reading and evaluating restores the entire noninjective original arrow. -/
theorem fixedOriginalRaw_roundtrip :
    (fixedOriginalRaw.toFixedArrow).arrow = Arrow.mk wholeHom :=
  congrArg FixedArrow.arrow
    ((fixedRawArrowEquiv (D := chosen) (names := names) (data := valueData)).apply_symm_apply fixedOriginal)

/-- Actual fixed change-groupoid evaluation still reads the same whole arrow
after forgetting only the evidence of the shared reduct. -/
theorem fixedOriginalRaw_groupoid :
    (FixedTotal.forget chosen names valueData).mapArrow.obj
      ((fixedRawEvaluation chosen names valueData).obj fixedOriginalRaw).of = Arrow.mk wholeHom :=
  fixedOriginalRaw_roundtrip

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
