import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChartExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # Nonlinear chart descent over D(2) and D(3)

The chart following Corollary 8.9 recovers its integral point from the
two restrictions. Separate tuples test the equation, unit and inverse conditions.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial

namespace CandidateChartDescentExamples

open SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-- The original independent nonlinear point satisfies both the equation and the unit condition. -/
def originalPoint : Examples.nonlinearPullbackChart.Point (R := ℤ) :=
  ⟨![0, 1], Examples.nonlinear_point_condition_positive⟩

/-- The original scalar unit polynomial is exactly one on the independent point. -/
theorem original_unit_value :
    aeval originalPoint.val (Examples.nonlinearPullbackChart.unitValue (0 : Fin 1)) = 1 := by
  change aeval (![0, 1] : Fin 2 → ℤ)
    (aeval (![MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2),
      MvPolynomial.X (1 : Fin 2)] : Fin 2 → MvPolynomial (Fin 2) ℤ)
      (MvPolynomial.X (1 : Fin 2))) = 1
  rw [MvPolynomial.aeval_X]
  change aeval (![0, 1] : Fin 2 → ℤ) (MvPolynomial.X (1 : Fin 2)) = 1
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Read the same legal nonlinear candidate on each member of the actual D(2), D(3) fppf family. -/
def localPoint (i : localCover.I₀) :
    Examples.nonlinearPullbackChart.Point (R := Γ(localCover.X i, ⊤)) :=
  Examples.nonlinearPullbackChart.mapPoint (Algebra.ofId ℤ Γ(localCover.X i, ⊤)) originalPoint

/-- The same independent local tuple has the original zero and unit coordinates on each actual cover member. -/
theorem localPoint_values (i : localCover.I₀) :
    (localPoint i).val (0 : Fin 2) = 0 ∧ (localPoint i).val (1 : Fin 2) = 1 := by
  constructor
  · change (Algebra.ofId ℤ Γ(localCover.X i, ⊤)) (0 : ℤ) = 0
    exact map_zero _
  · change (Algebra.ofId ℤ Γ(localCover.X i, ⊤)) (1 : ℤ) = 1
    exact map_one _

/-- Its original local inverse equation is generated without any added inverse-cocycle input. -/
theorem localPoint_inverse_equation (i : localCover.I₀) :
    Examples.nonlinearPullbackChart.extendedPoint (localPoint i) (.inr (0 : Fin 1)) *
      aeval (localPoint i).val (Examples.nonlinearPullbackChart.unitValue (0 : Fin 1)) = 1 :=
  Examples.nonlinearPullbackChart.extendedPoint_inverse_mul (localPoint i) (0 : Fin 1)

/-- The original equation-negative point is still rejected by the very same chart. -/
theorem original_equation_negative :
    ¬ Examples.nonlinearPullbackChart.PointCondition (![1, 1] : Fin 2 → ℤ) :=
  Examples.nonlinear_point_condition_equation_negative

/-- The original unit-negative point is rejected independently of its valid equation. -/
theorem original_unit_negative :
    ¬ Examples.nonlinearPullbackChart.PointCondition (![0, 0] : Fin 2 → ℤ) :=
  Examples.nonlinear_point_condition_unit_negative

/-- A wrong inverse is rejected at the same legal original point, rather than becoming a second witness. -/
theorem original_wrong_inverse :
    ¬ (2 : ℤ) * aeval originalPoint.val
      (Examples.nonlinearPullbackChart.unitValue (0 : Fin 1)) = 1 := by
  rw [original_unit_value, mul_one]
  exact (by decide : (2 : ℤ) ≠ 1)

/-- The original integral affine test retains its original structural map to Spec ℤ. -/
def originalTest : Over (Spec (CommRingCat.of ℤ)) := Over.mk (𝟙 _)

/-- The same independent legal nonlinear tuple is read in the actual global-section algebra of Spec ℤ. -/
def originalTestPoint : Examples.nonlinearPullbackChart.TestPoint originalTest := by
  letI := SHIGURE.globalSectionsAlgebra originalTest
  exact Examples.nonlinearPullbackChart.mapPoint (Algebra.ofId ℤ Γ(originalTest.left, ⊤)) originalPoint

/-- The actual D(2), D(3) charts carry the original tuple restricted along their original structural triangles. -/
def actualLocalPoint (i : localCover.I₀) :
    Examples.nonlinearPullbackChart.TestPoint (coverTest originalTest localCover i) :=
  Examples.nonlinearPullbackChart.restrictTestPoint (coverTestMap originalTest localCover i) originalTestPoint

/-- The two actual nonlinear local candidates glue to exactly one independent global point, with every original component recovered. -/
theorem actual_two_three_point_descent :
    ∃! x : Examples.nonlinearPullbackChart.TestPoint originalTest,
      ∀ i, Examples.nonlinearPullbackChart.restrictTestPoint (coverTestMap originalTest localCover i) x =
        actualLocalPoint i :=
  Examples.nonlinearPullbackChart.existsUnique_testPoint_of_fppf originalTest localCover actualLocalPoint
    (Examples.nonlinearPullbackChart.restrictTestPoint_compatible originalTest localCover originalTestPoint)

/-- Recovering the original two nonlinear chart points restores the whole independent global tuple, not merely its support. -/
theorem actual_two_three_point_whole_recovery
    (x : Examples.nonlinearPullbackChart.TestPoint originalTest)
    (recovers : ∀ i, Examples.nonlinearPullbackChart.restrictTestPoint
      (coverTestMap originalTest localCover i) x = actualLocalPoint i) : x = originalTestPoint := by
  obtain ⟨y, _hy, unique⟩ := actual_two_three_point_descent
  exact (unique x recovers).trans (unique originalTestPoint (fun _ => rfl)).symm

end CandidateChartDescentExamples
end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart
