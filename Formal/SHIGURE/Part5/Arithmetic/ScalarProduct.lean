import Formal.SHIGURE.Part5.Arithmetic.ScalarLaplacian
import Formal.SHIGURE.Part5.Arithmetic.ScalarSpectrum
import Formal.SHIGURE.Part5.Arithmetic.ScalarTorsion

/-!
# 例C.8　整数倍の二項複体での積公式

## Implementation notes

定理C.7 の左辺を非零固有値の積から、右辺を調和格子の体積とねじれ群の位数から
独立に求める。右辺で現れる絶対値は位数を二乗してから除き、負の整数も扱う。
-/

namespace SHIGURE.IntegerRegulator.Two
open SHIGURE.Diagnostic

/-- 例C.8 のレギュレータ計算用補題。調和空間が零なら、その中の射影格子も
零次元なので、補題C.6 の空基底の体積を適用できる。 -/
private theorem regulator_of_harmonic_eq_bot {C : CochainComplex (ModuleCat.{0} ℤ) ℤ}
    (G : Metric C) (n : ℤ) (h : Hodge.harmonic (G.d (n-1) n) (G.d n (n+1)) = ⊥) :
    G.regulator n = 1 := by
  haveI := Submodule.subsingleton_iff_eq_bot.mpr h
  exact Lattice.volume_zero (G.projected n)

variable (m : ℤ) (hm : m ≠ 0)
include hm

/-- 例C.8 の次数 0 の調和空間。本文の非零条件により、ラプラシアンの
倍率 m² が非零になる。 -/
theorem harmonic_scalar_zero :
    Hodge.harmonic ((metric (scalar m)).d (0-1) 0) ((metric (scalar m)).d 0 (0+1)) = ⊥ := by
  rw [Hodge.harmonic, laplacian_scalar_zero, LinearMap.ker_smul _ _
    (pow_ne_zero 2 (Int.cast_ne_zero.mpr hm)), LinearMap.ker_id]

/-- 例C.8 の次数 1 の調和空間。本文の非零条件を次数 1 の倍率 m² に使う。 -/
theorem harmonic_scalar_one :
    Hodge.harmonic ((metric (scalar m)).d (1-1) 1) ((metric (scalar m)).d 1 (1+1)) = ⊥ := by
  rw [Hodge.harmonic, laplacian_scalar_one, LinearMap.ker_smul _ _
    (pow_ne_zero 2 (Int.cast_ne_zero.mpr hm)), LinearMap.ker_id]

/-- 例C.8 の R₀。本文の非零条件で `harmonic_scalar_zero` を適用する。 -/
theorem regulator_scalar_zero : (metric (scalar m)).regulator 0 = 1 :=
  regulator_of_harmonic_eq_bot _ _ (harmonic_scalar_zero m hm)

/-- 例C.8 の R₁。本文の非零条件で `harmonic_scalar_one` を適用する。 -/
theorem regulator_scalar_one : (metric (scalar m)).regulator 1 = 1 :=
  regulator_of_harmonic_eq_bot _ _ (harmonic_scalar_one m hm)

/-- 例C.8 の定理C.7 左辺。二項複体の唯一の因子を本文の非零条件下で η₀ から求める。 -/
theorem lapProduct_scalar : (metric (scalar m)).lapProduct 1 = (m : ℝ) ^ 2 := by
  rw [lapProduct_one, ← energyProduct_zero, energyProduct_scalar m hm]

/-- 例C.8 の定理C.7 右辺。`Two.product` に現れる二つのレギュレータと
ねじれ群の位数を本文の非零条件下で代入する。 -/
theorem regulator_product_scalar :
    (metric (scalar m)).regulator 0 ^ 2 / (metric (scalar m)).regulator 1 ^ 2 *
      (torsionOrder (complex (scalar m)) 1 : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
  rw [regulator_scalar_zero m hm, regulator_scalar_one m hm, torsionOrder_scalar m hm,
    one_pow, div_one, one_mul, Nat.cast_natAbs, Int.cast_abs, sq_abs]

end SHIGURE.IntegerRegulator.Two
