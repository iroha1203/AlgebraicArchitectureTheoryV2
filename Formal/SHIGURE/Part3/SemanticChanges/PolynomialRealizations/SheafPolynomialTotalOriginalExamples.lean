import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTotalComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeOriginalExamples

/-! # Readback of the original merged-sort change in the raw polynomial groupoid -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.TotalComparisons.OriginalExamples

open AlgebraicGeometry CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Use the merged-sort collapse as the input arrow for testing recovery of a noninjective change in
Theorem 7.6. -/
private abbrev original := FramedModeOriginalExamples.MergedSort.collapse

/-- The actual merged-sort collapse is accepted with its original independent endpoints. -/
def originalCollapse : MixedChange (𝟭 PolynomialTheory) base :=
  MixedChange.ofArrow (Arrow.mk original)

/-- Reading the primitive arrow in the original total category returns the entire collapse. -/
theorem originalCollapse_arrow : originalCollapse.toArrow = Arrow.mk original := rfl

/-- Reading the same raw arrow retains the original failure of state injectivity. -/
theorem originalCollapse_state_not_injective :
    ¬ Function.Injective
      (((LocallyFreePolynomialModels.evaluate base (𝟙 base)).map
        originalCollapse.toArrow.hom.fiber).hom.onSort SortName.state) :=
  FramedModeOriginalExamples.MergedSort.collapse_native_not_injective

end SHIGURE.PolynomialRealizations.TotalComparisons.OriginalExamples
