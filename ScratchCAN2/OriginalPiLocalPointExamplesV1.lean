import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples

/-! # The original populated quadratic Pi in its actual sheaf realization

The original chart point generates its actual fixed mark and recovers every
original coordinate. The same original Law-negative array and wrong unit
inverse are rejected by the actual full-object readout.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointLocal.OriginalPiExamples
open SHIGURE.SemanticChanges.CompletionCandidates
open GeneralQuadraticExamples
open SHIGURE.PolynomialRealizations

/-- The same populated original quadratic Pi supplies its actual fixed mark;
its fixed data is the original prescribed structure, not a newly chosen reduct. -/
def originalFixedMark := fixedMark quadraticSpec quadraticChartPoint ()

/-- Full extraction returns the same original chart point with its original
Law, shared/fixed blocks, inverse edges, parameter, equation and unit. -/
theorem originalPoint_recovers :
    quadraticSpec.chartPointCandidateEquiv.symm
      (candidate quadraticSpec quadraticChartPoint) = quadraticChartPoint :=
  point_recovers quadraticSpec quadraticChartPoint

/-- The original Law-negative raw array is rejected on this same full Pi,
including when it is compared with an actual generated local sheaf readout. -/
theorem originalBadRaw_rejected :
    ¬ ∃ x : quadraticSpec.chart.Point (R := ℤ),
      PolynomialCandidateFullObject.rawData (R := ℤ) quadraticSpec
        (Realization.model (native quadraticSpec x)) (Realization.edge (native quadraticSpec x))
        (Realization.frame (native quadraticSpec x)) (Realization.parameter (native quadraticSpec x)) = badRaw := by
  rintro ⟨x, bad⟩
  apply badRaw_not_candidate
  exact ⟨quadraticSpec.chartPointCandidateEquiv x,
    (raw_recovers quadraticSpec x).symm.trans bad⟩

/-- A wrong inverse two is rejected by the original unit value of that same
actual full-Pi local readout, rather than by a replacement test model. -/
theorem originalWrongInverse_rejected :
    ¬ (2 : ℤ) * MvPolynomial.aeval
      (PolynomialCandidateFullObject.rawData (R := ℤ) quadraticSpec
        (Realization.model (native quadraticSpec quadraticChartPoint))
        (Realization.edge (native quadraticSpec quadraticChartPoint))
        (Realization.frame (native quadraticSpec quadraticChartPoint))
        (Realization.parameter (native quadraticSpec quadraticChartPoint))).coordinates
      (quadraticSpec.unitValue ()) = 1 := by
  rw [raw_recovers quadraticSpec quadraticChartPoint, chartPoint_recovers_candidate]
  have originalUnit := quadraticCandidate.unitEquation ()
  rw [quadraticCandidate_unitInverse, one_mul] at originalUnit
  rw [originalUnit, mul_one]
  exact (by decide : (2 : ℤ) ≠ 1)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointLocal.OriginalPiExamples
