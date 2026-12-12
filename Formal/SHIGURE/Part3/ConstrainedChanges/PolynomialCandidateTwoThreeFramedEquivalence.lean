import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalMarkedArrays
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeOriginalEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeMatrixAtlasExample

/-! # Two independent tests of the framed object equivalence

## Implementation notes

One nonlinear example tests mixed descent with parallel generators.
A second tests two fixed identifications, shared frames and a retained
column. The positive unit record belongs to D(3) alone. The obstruction
for the opposite prescription applies to every possible atlas.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory IndependentMarkedDiagram

namespace AtlasExample

/-- The original two charts lie in the domain of the restricted
equivalence, including their noninvertible state maps. -/
theorem original_overlap : ∀ e s, (explicitData false).matrixOverlap e s := by
  apply (explicitData false).matrix_iff_native_laws.mpr
  change (explicitData false).nativeDiagram.Laws
  rw [explicitData_native]
  exact onCharts_positive_laws

/-- Both families survive the unrestricted round trip, even the one
whose second chart breaks the mixed overlap. -/
theorem original_roundtrip (altered : Bool) :
    (explicitData altered).toFramedNative = onCharts altered :=
  (onCharts altered).toExplicit_toFramedNative _

/-- Realization cannot turn the altered arrays into compatible data. -/
theorem altered_not_compatible : ¬ (explicitData true).toFramedNative.native.Laws :=
  fun h => twoThreeMatrixOverlap_rejects_altered ((explicitData true).matrix_iff_native_laws.mpr h)

end AtlasExample

namespace MarkedAtlasExample

open AtlasExample (charts)

/-- The actual D(3) chart with its retained column and two fixed names. -/
private abbrev chartAtlas :=
  originalOrdinaryUnitDiagram.originalExplicitAtlas ordinaryUnit_relations charts ordinaryUnitCharts

/-- The original comparison maps and inverse record give a point of the
local marked equivalence on D(3). -/
def positiveChartMarks :
    chartAtlas.chartFixedArrays integral (1 : Fin 2) ×
      chartAtlas.prescribedRecord ordinaryStatePrescription (1 : Fin 2) := by
  have valid := (originalOrdinaryUnitDiagram.originalExplicitAtlas_chart_iff ordinaryUnit_relations
    charts ordinaryUnitCharts ordinaryStatePrescription (1 : Fin 2)).mp
    (ordinaryUnitCharts_three.symm ▸ ordinaryUnit_allowed_positive)
  exact ⟨originalOrdinaryUnitDiagram.affineFixedIdentificationMatrices
    (OriginalAffineTest.toFramedAffineChart originalOrdinaryUnitDiagram (ordinaryUnitCharts (1 : Fin 2))),
    Classical.choice valid.2, valid.1⟩

/-- The full fixed isomorphisms and semantic unit tests re-encode to
exactly the matrices and inverse entries supplied on D(3). -/
theorem positiveChartMarks_roundtrip :
    let E := chartAtlas.chartMarksEquiv ordinaryStatePrescription (1 : Fin 2)
    E.symm (E positiveChartMarks) = positiveChartMarks :=
  (chartAtlas.chartMarksEquiv ordinaryStatePrescription (1 : Fin 2)).symm_apply_apply _

/-- No choice of tests for this diagram realizes the opposite prescribed
section and the extra records simultaneously across the cover. -/
theorem signed_no_prescribed_records :
    ¬ ∃ (U : Scheme.AffineOpenCover.{0,0} integral.left)
      (tests : ∀ r, originalOrdinaryUnitDiagram.OriginalAffineTest (U.f r)),
      Nonempty (∀ r, (originalOrdinaryUnitDiagram.originalExplicitAtlas ordinaryUnit_relations U tests).prescribedRecord
        signedStatePrescription r) := by
  rintro ⟨U, tests, ⟨w⟩⟩
  exact ordinaryUnit_no_signed_records ⟨U, tests, fun r => (w r).property, ⟨fun r => (w r).val⟩⟩

end MarkedAtlasExample
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
