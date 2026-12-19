import Formal.SHIGURE.Part5.Arithmetic.Two

/-!
# 例C.8　二項複体の二つの積

## Implementation notes

二項の場合の交互積を定理C.7 に適用し、両例で同じ正規化が使われることを明示する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Two
variable {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℤ)

/-- 例C.8 の η₀ は整数微分行列から計算した g₁。 -/
theorem energyProduct_zero :
    (metric A).energyProduct 0 = (modulus A : ℝ) := by
  have h := eta_realD_eq_modulus (complex A) 1 ((metric A).coord 0) ((metric A).coord 1)
    (basis A 0) (basis A 1) (orthonormal A 0) (orthonormal A 1)
  rw [differential_eq] at h
  exact h

/-- 例C.8 の二項複体では次数 1 から先の微分は零。 -/
theorem energyProduct_one : (metric A).energyProduct 1 = 1 := by
  haveI := outside A (1+1) (by decide)
  haveI := (metric A).space_subsingleton (1+1)
  rw [Metric.energyProduct, show (metric A).d 1 (1+1) = 0 from Subsingleton.elim _ _, eta_zero]

/-- 例C.8 の左辺での唯一の非自明な因子。 -/
theorem lapProduct_one : (metric A).lapProduct 1 = (modulus A : ℝ) := by
  rw [Metric.lapProduct_eq, energyProduct_one, mul_one]
  exact energyProduct_zero A

/-- 例C.8 の両辺を定理C.7 の実際の積公式で比較する。 -/
theorem product :
    (modulus A : ℝ) = (metric A).regulator 0 ^ 2 / (metric A).regulator 1 ^ 2 *
      (torsionOrder (complex A) 1 : ℝ) ^ 2 := by
  have h := (metric A).product_standard (orthonormal A) 1 (outside A)
  norm_num [Finset.prod_range_succ, lapProduct_one, div_eq_mul_inv] at h ⊢
  exact h

end Two

end SHIGURE.IntegerRegulator
