import Formal.SHIGURE.Part5.Arithmetic.Spectral
import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume

/-!
# 定理C.7　単射による格子基底の体積の変化

## Implementation notes

補題C.6 の射影格子から得られる基底をそのまま使えるように、任意の実基底で
像の Gram 行列を元の Gram 行列と随伴合成の表現行列の積に分解する。
像の正規直交基底を選ぶ手順を省き、終域を像に制限せずに体積の二乗を比較する。
-/

open Matrix Polynomial Module
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator

open Lattice

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    {I : Type*} [Fintype I] [DecidableEq I]

/-- 定理C.7 の `spectrumProduct` の計算補題。微分を核の直交補に制限したときの
随伴合成のように、有限次元の単射では特性多項式に零根が現れない。 -/
theorem spectrumProduct_of_injective (A : U →ₗ[ℝ] U) (h : Function.Injective A) :
    spectrumProduct A = |A.det| := by
  have hd : A.det = (-1) ^ finrank ℝ U * A.charpoly.coeff 0 := by
    rw [← LinearMap.det_toMatrix (finBasis ℝ U), Matrix.det_eq_sign_charpoly_coeff,
      LinearMap.charpoly_toMatrix, Fintype.card_fin]
  have h0 : ¬A.charpoly.IsRoot 0 := by
    intro hr
    refine (LinearMap.det_eq_zero_iff_ker_ne_bot (f := A)).mp ?_ (LinearMap.ker_eq_bot.mpr h)
    rw [hd, coeff_zero_eq_eval_zero, hr.eq_zero, mul_zero]
  rw [spectrumProduct_eq, primeFactorValue_eq, rootMultiplicity_eq_zero h0, pow_zero,
    divByMonic_one, hd, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]

/-- 定理C.7 の体積比較に用いる Gram 行列の公式。本文の任意の正定値内積で
随伴を取り、有限実基底の座標展開を使う。 -/
theorem gram_map_basis (a : U →ₗ[ℝ] V) (b : Basis I ℝ U) :
    gram ℝ (fun i => a (b i)) = gram ℝ b * LinearMap.toMatrix b b (a.adjoint.comp a) := by
  ext i j
  rw [gram_apply, ← LinearMap.adjoint_inner_right, mul_apply]
  simpa only [inner_sum, real_inner_smul_right, gram_apply, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, mul_comm] using
    congrArg (fun x => ⟪b i, x⟫_ℝ) (b.sum_repr (a.adjoint (a (b j)))).symm

/-- 定理C.7 の `eta` による体積変換。単射性は微分を核の直交補に制限して得る。
基底には補題C.6 で得た射影格子の整数基底を実係数に拡張して使える。 -/
theorem content_map_sq_of_injective (a : U →ₗ[ℝ] V) (h : Function.Injective a)
    (b : Basis I ℝ U) :
    content (fun i => a (b i)) ^ 2 = eta a * content b ^ 2 := by
  have hinj : Function.Injective (a.adjoint.comp a) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply h
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← LinearMap.adjoint_inner_right,
      ← LinearMap.comp_apply, hx, inner_zero_right]
  have habs (v : I → V) : content v ^ 2 = |(gram ℝ v).det| := by
    rw [content_eq, Real.sq_sqrt (posSemidef_gram ℝ v).det_nonneg,
      abs_of_nonneg (posSemidef_gram ℝ v).det_nonneg]
  rw [habs, gram_map_basis, det_mul, LinearMap.det_toMatrix, abs_mul,
    abs_of_nonneg (posSemidef_gram ℝ b).det_nonneg, eta_eq, spectrumProduct_of_injective _ hinj,
    content_eq, Real.sq_sqrt (posSemidef_gram ℝ b).det_nonneg, mul_comm]

end SHIGURE.IntegerRegulator
