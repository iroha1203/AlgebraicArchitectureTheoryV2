import Formal.SHIGURE.Part5.Arithmetic.AffineDegree
import Formal.SHIGURE.Part5.Arithmetic.Based
import Formal.SHIGURE.Part5.Arithmetic.RepairTest

/-!
# 例16.30　原始操作からの整数行列と検査の法

## Implementation notes

候補辺と面の整数座標で標準基底を運ぶ。任意の有限自由基底では単元による
符号の変更が起こり得るため、平行移動 1 に対応する各生成元を指定する。
構成16.28 の複体に補題C.4 の行列化を適用してから `Example.twice` と同定し、
同じ基底で右辺 −δ の座標も求める。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine
open Module SHIGURE.Ariadne.Integral SHIGURE.IntegerRegulator

variable (t : ℤ)

/-- 例16.30 の一次基底。固定操作の平行移動量 t に対して `oneCoord` が候補辺を指定する。 -/
def oneBasis : Basis (Fin 1) ℤ ((integral t).X 1) :=
  (Basis.singleton (Fin 1) ℤ).map (oneCoord t).toIntLinearEquiv

/-- 例16.30 の二次基底。同じ t に対して `twoCoord` が指定面の座標を与える。 -/
def twoBasis : Basis (Fin 1) ℤ ((integral t).X 2) :=
  (Basis.singleton (Fin 1) ℤ).map (twoCoord t).toIntLinearEquiv

/-- 例16.30 の `oneBasis` の唯一の元は、候補辺の補正量 1 に対応する。 -/
theorem oneBasis_apply (i : Fin 1) : oneBasis t i = oneCoord t 1 := by
  rw [oneBasis, Basis.map_apply, Basis.singleton_apply]
  rfl

/-- 例16.30 の `twoBasis` による任意の面座標 m の読み戻し。 -/
theorem twoBasis_repr_twoCoord (m : ℤ) (i : Fin 1) :
    (twoBasis t).repr (twoCoord t m) i = m := by
  change (Basis.singleton (Fin 1) ℤ).repr ((twoCoord t).symm (twoCoord t m)) i = m
  rw [AddEquiv.symm_apply_apply, Basis.singleton_repr]

/-- 例16.30 の整数修復行列。微分の値は原始操作からの計算 `d_oneCoord` による。 -/
theorem differential_eq_twice :
    differential (integral t) 2 (oneBasis t) (twoBasis t) = Example.twice := by
  ext i j
  rw [differential_apply]
  change (twoBasis t).repr (((integral t).d 1 2).hom (oneBasis t j)) i = _
  rw [oneBasis_apply, d_oneCoord, twoBasis_repr_twoCoord, mul_one]
  rfl

/-- 例16.30 の g₂。補題C.4 の法を `differential_eq_twice` と `Example.modulus_twice` で求める。 -/
theorem modulus_differential :
    modulus (differential (integral t) 2 (oneBasis t) (twoBasis t)) = 4 := by
  rw [differential_eq_twice, Example.modulus_twice]

/-- 例16.30 の整数修復行列に対する右辺。固定操作からの値は `exampleTarget_val` による。 -/
theorem twoBasis_equivFun_exampleTarget :
    (twoBasis t).equivFun (exampleTarget t).val = fun _ => t := by
  funext i
  rw [Basis.equivFun_apply, exampleTarget_val, twoBasis_repr_twoCoord]

end SHIGURE.Ariadne.IntegerAffine
