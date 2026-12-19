import Formal.SHIGURE.Part5.Diagnostics.HodgeTriangle

/-!
# 系16.16a　同じ三角形の一定ベクトルのノルム

## Implementation notes

標準内積に対応する `EuclideanSpace.norm_eq` で三辺の二乗和を計算する。
実数・複素数の両方で同じ計算になるため、係数体ごとに分けず `RCLike` を使う。
-/

namespace SHIGURE.Diagnostic.Hodge.Triad

variable (𝕜 : Type*) [RCLike 𝕜]

/-- 系16.16a の標準内積に対する `flat` の API 補題。
本文の実数または複素数を係数とし、三辺の共通の値 `t` は任意に取れる。 -/
theorem norm_flat (t : 𝕜) : ‖flat 𝕜 t‖ = ‖t‖ * Real.sqrt 3 := by
  simp only [EuclideanSpace.norm_eq, flat_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _), mul_comm]

/-- 系16.16a の調和射影のノルムを求めるための `flat` の API 補題。
本文の実数または複素数の周期 `t` を三辺に等分した場合に用いる。 -/
theorem norm_flat_third (t : 𝕜) : ‖flat 𝕜 (t / 3)‖ = ‖t‖ / Real.sqrt 3 := by
  rw [norm_flat, norm_div, RCLike.norm_ofNat]
  apply (eq_div_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne').mpr
  rw [mul_assoc, Real.mul_self_sqrt (by norm_num), div_mul_cancel₀ _ (by norm_num)]

end SHIGURE.Diagnostic.Hodge.Triad
