import Formal.SHIGURE.Part5.Arithmetic.MetricTerms

/-!
# 定理C.7　次数ごとの体積とスペクトルの等式

## Implementation notes

同じ整数格子の部分群として微分像と飽和微分像の指数を使う。隣接二項の次数を明示することで、次の項の微分像と今の項のラプラシアンを対応させる。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Metric
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

/-- 定理C.7 の実微分の整数像の体積は、ねじれ群の位数と飽和微分像の体積の積。 -/
theorem volume_image :
    volume (G.image n) = (torsionOrder C n : ℝ) * G.satVol n :=
  volume_image_eq_torsionOrder_mul C n _ _ (G.coord (n+1))
    (G.basis (n-1)) (G.basis n) (G.basis (n+1))

/-- 定理C.7 のコサイクルの体積。整数閉元を調和射影して得る格子を使う。 -/
theorem volume_cycles : volume (G.cycles n) = G.satVol n * G.regulator n :=
  (G.projected_full_volume n).choose_spec.2

/-- 定理C.7 のラプラシアンの積公式。選択した正定値内積の随伴を用いる。 -/
theorem lapProduct_eq :
    G.lapProduct n = G.energyProduct (n-1) * G.energyProduct n := by
  have e : eta (G.d (n-1) n) = G.energyProduct (n-1) := by
    exact congrArg (fun m => eta (G.d (n-1) m)) (sub_add_cancel n 1).symm
  exact (spectrumProduct_laplacian _ _ (G.d_comp n)).trans (congrArg (· * G.energyProduct n) e)

/-- 定理C.7 の η の計算での分母を払った等式。前後二つの次数は隣接する。 -/
theorem image_cycles_sq (m : ℤ) (hm : m = n+1) :
    volume (G.image m) ^ 2 * volume (G.cycles n) ^ 2 =
      G.energyProduct n * G.covol n ^ 2 := by
  subst m
  have e : volume (G.image (n+1)) =
      volume ((G.lattice n).map ((G.d n (n+1)).restrictScalars ℤ)) :=
    congrArg (fun r => volume ((G.lattice r).map ((G.d r (n+1)).restrictScalars ℤ)))
      (add_sub_cancel_right n 1)
  rw [e]
  exact volume_kernel_image (G.d n (n+1)) (G.lattice n)

/-- 定理C.7 の η は各次数の整数ねじれ、飽和微分像、調和レギュレータ、
項の体積から求まる。任意の正定値内積を許す。 -/
theorem energyProduct_eq :
    G.energyProduct n = (torsionOrder C (n+1) : ℝ) ^ 2 * G.satVol n ^ 2 *
      G.regulator n ^ 2 * G.satVol (n+1) ^ 2 / G.covol n ^ 2 := by
  have h := G.image_cycles_sq n (n+1) rfl
  rw [volume_image, volume_cycles, mul_pow, mul_pow] at h
  apply (eq_div_iff (pow_ne_zero _ (volume_pos (G.lattice n)).ne')).mpr
  rw [← h]
  ac_rfl

end Metric

end SHIGURE.IntegerRegulator
