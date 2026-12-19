import Formal.SHIGURE.Part5.Arithmetic.MetricInteger
import Formal.SHIGURE.Part5.Arithmetic.MetricGlobal

/-!
# 定理C.7　標準内積におけるねじれの上界

## Implementation notes

次数 n に入る微分で体積公式を使い、標準内積で体積の二乗が正整数であることから整除性を得る。法の全素因数がねじれを与えるとは限らないため、最後は不等式とする。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Metric
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

open Finset
variable (hn : ∀ m, Orthonormal ℝ (fun l => embed C m (G.coord m) (G.basis m l)))

include hn

/-- 定理C.7 で指定整数基底を正規直交としたとき、交互積の最後の因子が消える。 -/
theorem product_standard (m : ℕ) (h : ∀ n : ℤ, n < 0 ∨ (m : ℤ) < n → Subsingleton (C.X n)) :
    (∏ r ∈ range (m+1), G.lapProduct r ^ ((-1 : ℤ) ^ (r+1) * (r : ℤ))) =
    (∏ r ∈ range (m+1), G.regulator r ^ (2 * (-1 : ℤ) ^ r)) *
      (∏ r ∈ range m, (torsionOrder C (r+1) : ℝ) ^ (2 * (-1 : ℤ) ^ r)) := by
  have hv (r) : G.covol r = 1 := volume_integralLattice_eq_one C r _ _ (hn r)
  rw [G.product m h]
  simp only [hv, one_zpow, prod_const_one, mul_one]

variable [DecidableEq (G.Index (n-1))] [DecidableEq (G.Index n)]

/-- 定理C.7 の gₙ の積公式。正規直交性は本文の標準内積の選択に対応する。 -/
theorem modulus_eq_volume :
    (modulus (differential C n (G.basis (n-1)) (G.basis n)) : ℝ) =
      (torsionOrder C n : ℝ) ^ 2 * G.satVol n ^ 2 * volume (G.cycles (n-1)) ^ 2 := by
  have h := G.image_cycles_sq (n-1) n (sub_add_cancel n 1).symm
  have hv : G.covol (n-1) = 1 := volume_integralLattice_eq_one C _ _ _ (hn (n-1))
  have he : G.energyProduct (n-1) = eta (G.d (n-1) n) :=
    congrArg (fun m => eta (G.d (n-1) m)) (sub_add_cancel n 1)
  rw [G.volume_image, mul_pow, hv, one_pow, mul_one, he, G.eta_d_eq_modulus n hn] at h
  exact h.symm

/-- 定理C.7 のねじれ群の位数の二乗は補題C.4 の正整数を割る。 -/
theorem torsionOrder_sq_dvd :
    torsionOrder C n ^ 2 ∣ modulus (differential C n (G.basis (n-1)) (G.basis n)) := by
  obtain ⟨r, _, hr⟩ := G.exists_nat_satVol_sq n hn
  obtain ⟨s, _, hs⟩ := G.exists_nat_volume_cycles_sq (n-1) hn
  refine ⟨r * s, Nat.cast_injective (R := ℝ) ?_⟩
  rw [G.modulus_eq_volume n hn, hr, hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_assoc]

/-- 定理C.7 の標準内積でのねじれ群の位数の平方根上界。 -/
theorem torsionOrder_le_sqrt :
    (torsionOrder C n : ℝ) ≤
      Real.sqrt (modulus (differential C n (G.basis (n-1)) (G.basis n))) := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.le_of_dvd (modulus_pos _) (G.torsionOrder_sq_dvd n hn)

end Metric

end SHIGURE.IntegerRegulator
