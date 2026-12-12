import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalAtlasWitness
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeAtlasRejection

/-! # Evaluation on the marked integral diagram over D(2) and D(3)

## Implementation notes

The shared carrier and the retained column use the same chosen frames
as the polynomial diagram. The signed prescription changes only the
required value of one coordinate. The failure is independent of the
chosen atlas by the D(3) test of Definition 8.5.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory IndependentMarkedDiagram
open PolynomialCandidatePointPairwise.RawPairwiseGL
open AtlasExample (charts)

/-- The original shape has no named relations in this marked example. -/
theorem ordinaryUnit_relations : originalOrdinaryUnitDiagram.OriginalRelations :=
  fun i => nomatch i

/-- Both localizations carry the actual integral frames. -/
def ordinaryUnitCharts (r : charts.I₀) : originalOrdinaryUnitDiagram.OriginalAffineTest (charts.f r) where
  frame _ s := pullFreeFrame (charts.f r) (FixedOverlapExample.baseFrame s)
  shared _ _ _ := rfl

/-- The nonlinear vertex, shared carrier and retained section have
a common chart readout whose overlap evaluation recovers the action. -/
def ordinaryUnit_executionIso :
    (originalOrdinaryUnitDiagram.originalExplicitAtlas ordinaryUnit_relations charts
      ordinaryUnitCharts).executionOfMatrices
        (originalOrdinaryUnitDiagram.originalExplicitAtlas_overlap ordinaryUnit_relations charts ordinaryUnitCharts) ≅
      originalOrdinaryUnitDiagram.originalExecution ordinaryUnit_relations :=
  originalOrdinaryUnitDiagram.originalExplicitAtlas_executionIso ordinaryUnit_relations charts ordinaryUnitCharts

/-- The positive frame on D(3) is exactly the independent test. -/
theorem ordinaryUnitCharts_three :
    ordinaryUnitCharts (1 : Fin 2) = originalOrdinaryUnitTest false := by
  apply OriginalAffineTest.ext
  funext z s
  cases z
  cases s <;> rfl

/-- The inverse of three really occurs on the same chart that is used
in the matrix evaluation of the integral diagram. -/
theorem ordinaryUnit_chartWitness :
    Nonempty ((originalOrdinaryUnitDiagram.originalExplicitAtlas ordinaryUnit_relations charts
      ordinaryUnitCharts).chartWitness (T := integral) (1 : Fin 2)) := by
  have h := (originalOrdinaryUnitDiagram.originalExplicitAtlas_chart_iff ordinaryUnit_relations
    charts ordinaryUnitCharts ordinaryStatePrescription (1 : Fin 2)).mp
  exact (h (ordinaryUnitCharts_three.symm ▸ ordinaryUnit_allowed_positive)).2

/-- With the opposite prescription no cover and choice of frames can
realize both the prescribed values and the candidate inverse variables. -/
theorem ordinaryUnit_no_signed_records :
    ¬ ∃ (U : Scheme.AffineOpenCover.{0,0} integral.left)
      (tests : ∀ i, originalOrdinaryUnitDiagram.OriginalAffineTest (U.f i)),
      (∀ r i (h : i ∈ signedStatePrescription.labels),
        ((originalOrdinaryUnitDiagram.originalExplicitAtlas ordinaryUnit_relations U tests).core r).data.coordinates i =
          (Scheme.ΓSpecIso (U.X r)).commRingCatIsoToRingEquiv
            ((U.f r).appTop.hom (signedStatePrescription.value ⟨i, h⟩))) ∧
      Nonempty (∀ r, (originalOrdinaryUnitDiagram.originalExplicitAtlas ordinaryUnit_relations U tests).chartWitness
        (T := integral) r) := by
  rintro ⟨U, tests, records⟩
  exact ordinaryUnit_no_signed_atlas ⟨U, tests,
    (originalOrdinaryUnitDiagram.originalExplicitAtlas_valid_iff ordinaryUnit_relations U tests
      signedStatePrescription).mpr records⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
