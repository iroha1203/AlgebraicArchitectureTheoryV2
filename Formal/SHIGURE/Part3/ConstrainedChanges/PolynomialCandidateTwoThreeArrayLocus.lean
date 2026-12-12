import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeFramedEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeRegluedSection

/-! # Actual marked evaluation on the integral model

## Implementation notes

The retained section is recovered globally before testing the extra
unit. The positive prescription is checked on D(3) alone. For the
opposite prescription the obstruction holds across every atlas.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open IndependentMarkedDiagram
open AtlasExample (charts)

/-- This test of Theorem 8.6 uses the unit point of the integral state line before imposing
extra conditions.
The matrix evaluation retains the nonzero state section. -/
theorem evaluated_parameter_ne_zero :
    (originalOrdinaryUnitDiagram.evaluateOriginalArrays ordinaryUnit_relations charts ordinaryUnitCharts).parameter () ≠ 0 := by
  rw [originalOrdinaryUnitDiagram.evaluateOriginalArrays_eq ordinaryUnit_relations charts ordinaryUnitCharts]
  exact integral_parameter_ne_zero

/-- This local example of Theorem 8.6 uses the inverse of three in the chart ring.
The ordinary prescription and the unit three still hold on D(3)
after evaluating the actual arrays. -/
theorem evaluated_ordinary_three :
    (originalOrdinaryUnitDiagram.evaluateOriginalArrays ordinaryUnit_relations charts ordinaryUnitCharts).HasOriginalExtrasOn
      ordinaryStatePrescription
      (originalOrdinaryUnitDiagram.evaluatedArrayTest ordinaryUnit_relations charts ordinaryUnitCharts (1 : Fin 2)) :=
  (originalOrdinaryUnitDiagram.evaluatedArrayTest_valid_iff ordinaryUnit_relations charts ordinaryUnitCharts
    ordinaryStatePrescription (1 : Fin 2)).mpr (ordinaryUnitCharts_three.symm ▸ ordinaryUnit_allowed_positive)

/-- This obstruction for Theorem 8.6 uses the failure of five to be a unit on the chart at
three.
Even changing the entire presentation cannot make the recovered
charts satisfy the opposite prescription and the unit conditions. -/
theorem evaluated_no_signed_atlas :
    ¬ ∃ (U : Scheme.AffineOpenCover.{0,0} integral.left)
      (tests : ∀ r, originalOrdinaryUnitDiagram.OriginalAffineTest (U.f r)),
      ∀ r, (originalOrdinaryUnitDiagram.evaluateOriginalArrays ordinaryUnit_relations U tests).HasOriginalExtrasOn
        signedStatePrescription (originalOrdinaryUnitDiagram.evaluatedArrayTest ordinaryUnit_relations U tests r) := by
  rintro ⟨U, tests, valid⟩
  exact signed_no_prescribed_records ⟨U, tests,
    ⟨originalOrdinaryUnitDiagram.originalPrescribedRecords ordinaryUnit_relations U tests signedStatePrescription
      (fun r => (originalOrdinaryUnitDiagram.evaluatedArrayTest_valid_iff ordinaryUnit_relations U tests
        signedStatePrescription r).mp (valid r))⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
