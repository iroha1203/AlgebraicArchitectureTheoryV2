import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartDescent
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramResidualChart

/-! # Agreement of the original candidate inverse with the affine-chart inverse -/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec

open ConstrainedChanges MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Coordinate reindexing compares a raw chart array with the unchanged
original polynomial, before a point's equation witness is introduced. -/
private theorem chart_eval_rename_values (coord : Fin P.coordinateCount → R) (q : P.Ambient) :
    aeval coord (rename P.coordinateEnumeration q) =
      aeval (P.chartRawEquiv R coord).coordinates q := by
  rw [aeval_rename]
  have values : (P.chartRawEquiv R coord).coordinates = fun c => coord (P.coordinateEnumeration c) := by
    change P.rawCoordinateEquiv R ((P.rawCoordinateEquiv R).symm
      (fun c => coord (P.coordinateEnumeration c))) = fun c => coord (P.coordinateEnumeration c)
    exact (P.rawCoordinateEquiv R).apply_symm_apply _
  exact congrArg (fun f : P.Coordinate → R => aeval f q) values.symm

/-- The original unit polynomial at its numbered chart coordinate reads
the same scalar as its evaluation on the full coefficient array. -/
private theorem chartUnit_readout (x : P.chart.Point (R := R)) (i : P.UnitName) :
    aeval x.val (P.chart.unitValue (P.unitEnumeration i)) =
      aeval (P.chartPointCandidateEquiv x).data.coordinates (P.unitValue i) := by
  change aeval x.val (rename P.coordinateEnumeration
    (P.unitValue (P.unitEnumeration.symm (P.unitEnumeration i)))) =
      aeval (P.chartRawEquiv R x.val).coordinates (P.unitValue i)
  rw [Equiv.symm_apply_apply]
  exact P.chart_eval_rename_values x.val (P.unitValue i)

/-- The inverse coordinate of the affine chart is the very same inverse
entry recovered by the original candidate classifier in Theorem 8.6. -/
theorem chartPoint_unitInverse (x : P.chart.Point (R := R)) (i : P.UnitName) :
    (P.chartPointCandidateEquiv x).unitInverse i =
      P.chart.extendedPoint x (.inr (P.unitEnumeration i)) := by
  have h := P.chart.extendedPoint_inverse_mul x (P.unitEnumeration i)
  rw [P.chartUnit_readout x i] at h
  let c := P.chartPointCandidateEquiv x
  have unit : IsUnit (aeval c.data.coordinates (P.unitValue i)) :=
    isUnit_iff_exists_inv'.mpr ⟨c.unitInverse i, c.unitEquation i⟩
  exact unit.mul_right_cancel ((c.unitEquation i).trans h.symm)

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec
