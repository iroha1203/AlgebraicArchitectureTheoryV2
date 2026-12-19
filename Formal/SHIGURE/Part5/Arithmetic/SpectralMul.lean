import Formal.SHIGURE.Part5.Arithmetic.Spectral

/-!
# 定理C.7　非零固有値の積と合成順序

## Implementation notes

微分の始域と終域は次元が異なりうる。両空間で固有基底を選んで対応させる代わりに、
長方形行列の積の特性多項式に関する恒等式に `primeFactorValue` を適用する。
両辺の次元に由来する零根の因子は、重複度によらず値が 1 になる。
-/

open Polynomial Module

namespace SHIGURE.IntegerRegulator

/-- 定理C.7 の `primeFactorValue` の乗法性。特性多項式の非零性は
`LinearMap.charpoly_monic`、零根の因子の非零性は `pow_ne_zero` で得る。 -/
theorem primeFactorValue_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    primeFactorValue (p * q) = primeFactorValue p * primeFactorValue q := by
  have factor (f : ℝ[X]) :
      X ^ f.rootMultiplicity 0 * (f /ₘ X ^ f.rootMultiplicity 0) = f := by
    simpa only [map_zero, sub_zero] using f.pow_mul_divByMonic_rootMultiplicity_eq 0
  have h : p * q /ₘ X ^ (p * q).rootMultiplicity 0 =
      (p /ₘ X ^ p.rootMultiplicity 0) * (q /ₘ X ^ q.rootMultiplicity 0) := by
    apply mul_left_cancel₀ (pow_ne_zero ((p * q).rootMultiplicity 0) (X_ne_zero (R := ℝ)))
    rw [factor, rootMultiplicity_mul (mul_ne_zero hp hq), pow_add, mul_mul_mul_comm,
      factor, factor]
  simp only [primeFactorValue_eq, h, coeff_zero_eq_eval_zero, eval_mul, abs_mul]

/-- 定理C.7 の `primeFactorValue` の空積規約。零根の重複度は任意で、次数 0 も含む。 -/
theorem primeFactorValue_X_pow (n : ℕ) : primeFactorValue (X ^ n) = 1 := by
  have hm : ((X : ℝ[X]) ^ n).rootMultiplicity 0 = n := by
    simpa only [map_zero, sub_zero] using rootMultiplicity_X_sub_C_pow (0 : ℝ) n
  have hd : (X : ℝ[X]) ^ n /ₘ X ^ n = 1 := by
    simpa only [mul_one] using mul_divByMonic_cancel_left (1 : ℝ[X]) (monic_X.pow n)
  rw [primeFactorValue_eq, hm, hd, coeff_one_zero, abs_one]

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

/-- 定理C.7 の `spectrumProduct` の合成順序交換。本文の有限次元実内積空間で
微分と随伴に適用すると、ラプラシアンの第一項から前の次数の η が得られる。 -/
theorem spectrumProduct_comp (a : U →ₗ[ℝ] V) (b : V →ₗ[ℝ] U) :
    spectrumProduct (a.comp b) = spectrumProduct (b.comp a) := by
  let u := finBasis ℝ U
  let v := finBasis ℝ V
  have h := Matrix.charpoly_mul_comm' (LinearMap.toMatrix u v a) (LinearMap.toMatrix v u b)
  rw [← LinearMap.toMatrix_comp v u v, ← LinearMap.toMatrix_comp u v u,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix] at h
  have e := congrArg primeFactorValue h
  rw [primeFactorValue_mul (pow_ne_zero _ X_ne_zero) (a.comp b).charpoly_monic.ne_zero,
    primeFactorValue_mul (pow_ne_zero _ X_ne_zero) (b.comp a).charpoly_monic.ne_zero,
    primeFactorValue_X_pow, primeFactorValue_X_pow, one_mul, one_mul] at e
  exact e

end SHIGURE.IntegerRegulator
