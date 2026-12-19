import Formal.SHIGURE.Part5.Arithmetic.AffineMatrix
import Formal.SHIGURE.Part5.Arithmetic.AffineReal
import Formal.SHIGURE.Part5.Arithmetic.AffineReflection
import Formal.SHIGURE.Part5.Arithmetic.BasedHarmonic
import Formal.SHIGURE.Part5.Arithmetic.ResidueTest
import Formal.SHIGURE.Part5.Arithmetic.MetricStandard

/-!
# 例16.30　実調和射影と法 4 の検出

## Implementation notes

定理16.29 の核の対と構成16.28 の実際の修復で同じ閉元を使う。実解の存在は内積の選択に依存しないので任意の内積を許す。検査の法は候補辺と面の指定整数基底の微分から取る。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine
open SHIGURE.Ariadne.Integral SHIGURE.Diagnostic SHIGURE.IntegerRegulator
open SHIGURE.IntegerRegulator.Reflection

/-- 例16.30 の実調和射影。付録 C の任意の座標と内積で −1/2 による修復を使う。 -/
theorem harmonic_zero (G : SHIGURE.IntegerRegulator.Metric (integral 1)) :
    harmonicPart (integral 1) 2 (G.coord 1) (G.coord 2) (G.coord 3) (exampleTarget 1) = 0 :=
  (harmonicPart_zero_iff_range _ _ _ _ _ _).mpr (exampleTarget_mem_real_range 1)

/-- 例16.30 の指定類は法 4 でも非零。整数行列をそのまま係数変更して判定する。 -/
theorem residue_ne_zero :
    classOf (changeRing (integral 1) (ZMod 4)) 2
      (extendCycle (integral 1) 2 (ZMod 4) (exampleTarget 1)) ≠ 0 := by
  rw [Ne, extendCycle_zero_iff _ _ (oneBasis 1) (twoBasis 1), differential_eq_twice,
    twoBasis_equivFun_exampleTarget]
  simpa only [Int.cast_one] using Example.one_mod_four

/-- 例16.30 の対 (1,−1) の第一座標は定理16.29 の素数冪検査に失敗する。
補題C.4 の法の 2 進指数を同じ微分で確認する。 -/
theorem reflectionPair_detected :
    let g := modulus (differential (integral 1) 2 (oneBasis 1) (twoBasis 1))
    Nat.Prime 2 ∧ 2 ^ 2 ∣ g ∧ ¬ 2 ^ (2+1) ∣ g ∧
      classOf (changeRing (integral 1) (ZMod (2^2))) 2
        (extendCycle (integral 1) 2 (ZMod (2^2))
          (first (integralComparison 1) 2 reflectionPair)) ≠ 0 := by
  rw [modulus_differential, first_reflectionPair]
  exact ⟨Nat.prime_two, by decide, by decide, residue_ne_zero⟩

end SHIGURE.Ariadne.IntegerAffine
