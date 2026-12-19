import Formal.SHIGURE.Part5.Arithmetic.PeriodCircuitNorm
import Formal.SHIGURE.Part5.Arithmetic.PeriodBound

/-!
# 例16.30　三角形の整数周期下界

## Implementation notes

命題C.9 の最大値を実空間全体で計算し、周回サイクルを自由部分の基底として適用する。下界の鋭さは射影格子の具体的な生成元から別に検査する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period



open Two

/-- 例16.30 の三角形での L は一つの双対ノルムに等しい。 -/
theorem maxNorm_circuit :
    maxNorm (metric triangle) 1 (fun _ : Fin 1 => circuit) = Real.sqrt 3 := by
  simp [maxNorm, norm_circuit]

local notation "h₁" => harmonicPart (complex triangle) 1 (Metric.coord (metric triangle) (1-1))
  (Metric.coord (metric triangle) 1) (Metric.coord (metric triangle) (1+1))

/-- 例16.30 の下界。例C.8 の標準内積と実際の三角形の整数基底に命題C.9 を適用する。 -/
theorem triangle_bound (z : Fin 3 → ℤ) :
    h₁ (edge z) = 0 ∨
      1 / Real.sqrt 3 ≤ ‖h₁ (edge z)‖ := by
  have h := separation (metric triangle) 1 (fun _ : Fin 1 => circuit) circuitBasis
    (fun i => (circuitBasis_apply i).symm) (edge z)
  rw [maxNorm_circuit] at h
  rw [one_div]
  exact h

/-- 例16.30 の下界は周期 1 の整数辺で達成される。 -/
theorem triangle_attained :
    ‖edgeHarmonic.orthogonalProjection (edgeEmbed ![1,0,0])‖ = 1 / Real.sqrt 3 := by
  rw [projection_triangle]
  change ‖((1 : ℤ) + 0 + 0) • third‖ = _
  rw [add_zero, add_zero, one_smul, norm_eq_sqrt_real_inner, inner_third,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

end Period

end SHIGURE.IntegerRegulator
