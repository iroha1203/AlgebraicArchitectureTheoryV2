import Formal.SHIGURE.Part5.Arithmetic.AffineDegree
import Formal.SHIGURE.Part5.Arithmetic.BasedTensor
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# 例16.30　実係数の修復

## Implementation notes

固定操作の平行移動量を `t` とし、例の元の塔と比較先をそれぞれ `t = 1, 2` で扱う。
実数の等式だけでは構成16.28 の微分像との対応が残らないので、付録C の係数変更を
`integral t` に適用する。実修復を純テンソルで書くと、整数微分の係数 −2 を
実係数側に移して −1/2 と掛け合わせられる。
-/

open TensorProduct
namespace SHIGURE.Ariadne.IntegerAffine
open SHIGURE.Ariadne.Integral SHIGURE.IntegerRegulator

/-- 例16.30 の実修復。固定操作の移動量 `t` に対する微分と右辺は
`d_oneCoord` と `exampleTarget_val` から得る。特に `t = 1` で補正は −1/2。 -/
theorem d_real_repair (t : ℤ) :
    ((changeRing (integral t) ℝ).d 1 2).hom ((-1 / 2 : ℝ) ⊗ₜ[ℤ] oneCoord t t) =
      (extendCycle (integral t) 2 ℝ (exampleTarget t)).val := by
  have h : -(-1 / 2 + -1 / 2 : ℝ) = 1 := by norm_num
  rw [changeRing_d_tmul, d_oneCoord, extendCycle_val, exampleTarget_val,
    neg_mul, two_mul, map_neg, map_add, tmul_neg, tmul_add, ← add_tmul, ← neg_tmul, h]

/-- 例16.30 の調和射影の計算に使う微分像判定。移動量 `t` ごとに
`d_real_repair` が原像を与えるため、内積や基底の選択を要しない。 -/
theorem exampleTarget_mem_real_range (t : ℤ) :
    (extendCycle (integral t) 2 ℝ (exampleTarget t)).val ∈
      LinearMap.range ((changeRing (integral t) ℝ).d 1 2).hom :=
  ⟨_, d_real_repair t⟩

end SHIGURE.Ariadne.IntegerAffine
