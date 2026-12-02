import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart

/-! # Independent points of a nonlinear evaluation chart

The affine-chart assertion following Corollary 8.9 is tested on the
polynomial evaluation `(x₀, x₁) ↦ (x₀ * x₁, x₁)` over the integers.
The independent conditions are that the first output vanishes and the
second output is a unit. The positive and negative points use the same
actual pullback chart and its proved point-condition comparison.
-/

namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart.Examples

open MvPolynomial

noncomputable section

/-- A concrete instance of Corollary 8.9's polynomial pullback construction.
Implementation notes: there are no pre-existing equations; the nonlinear
first output is constrained to zero and the second output is required to
be a unit. The conditions are specified before choosing any test point. -/
def nonlinearPullbackChart : PolynomialEvaluationChart ℤ :=
  pullback
    (fun i : Fin 0 => Fin.elim0 i)
    (![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
      MvPolynomial.X (1 : Fin 2)] : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (fun _ : Fin 1 => MvPolynomial.X (0 : Fin 2))
    (fun _ : Fin 1 => MvPolynomial.X (1 : Fin 2))

/-- The general pullback comparison computes both independent conditions
for this nonlinear fixture; no chart-point certificate is assumed. -/
private theorem nonlinear_pointCondition_iff (x : Fin 2 → ℤ) :
    nonlinearPullbackChart.PointCondition x ↔
      x 0 * x 1 = 0 ∧ IsUnit (x 1) := by
  change (pullback
    (fun i : Fin 0 => Fin.elim0 i)
    (![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
      MvPolynomial.X (1 : Fin 2)] : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (fun _ : Fin 1 => MvPolynomial.X (0 : Fin 2))
    (fun _ : Fin 1 => MvPolynomial.X (1 : Fin 2))).PointCondition x ↔
      x 0 * x 1 = 0 ∧ IsUnit (x 1)
  rw [pullback_pointCondition]
  simp

/-- The independent point `(0, 1)` satisfies both conditions from the
Corollary 8.9 chart assertion, providing its concrete positive instance. -/
theorem nonlinear_point_condition_positive :
    nonlinearPullbackChart.PointCondition (![0, 1] : Fin 2 → ℤ) := by
  rw [nonlinear_pointCondition_iff]
  simp

/-- At `(1, 1)` the unit condition holds but the nonlinear equation fails;
this negative instance tests the equation part of the same chart. -/
theorem nonlinear_point_condition_equation_negative :
    ¬ nonlinearPullbackChart.PointCondition (![1, 1] : Fin 2 → ℤ) := by
  rw [nonlinear_pointCondition_iff]
  simp

/-- At `(0, 0)` the nonlinear equation holds but the unit condition fails;
this negative instance tests the unit part of the same chart. -/
theorem nonlinear_point_condition_unit_negative :
    ¬ nonlinearPullbackChart.PointCondition (![0, 0] : Fin 2 → ℤ) := by
  rw [nonlinear_pointCondition_iff]
  simp

end

end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart.Examples
