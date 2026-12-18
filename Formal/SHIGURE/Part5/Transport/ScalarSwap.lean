import Formal.SHIGURE.Part5.Transport.ScalarConstant
import Mathlib.LinearAlgebra.Complex.Module

/-!
# 補題14.6a　スカラー制限で交換則が破れる例

## Implementation notes

同じ表示 `exchanged ℝ` の Law を複素数上と実数上で評価する。
第7章の署名の両 sort に複素直線を置き、交換則には一方の sort だけを使う。
次元の比較だけでは本文の二つの純テンソルを区別できないので、
制限した加群を通常の複素平面に写し、実部と虚部の積を計算する。
-/

open SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct

noncomputable section

namespace SHIGURE.Transport.Multilinear.Constant

/-- 補題14.6a の反例の制限前のモデル。複素直線のテンソル積を乗法で同定すると、
交換則は複素数の乗法の可換性に帰着する。 -/
def complexModel : Models (exchanged ℝ) ℂ where
  obj := {
    carrier := fun _ => ModuleCat.of ℂ ℂ
    total _ := {
      toFun := fun _ => 1
      map_update_add' _ i _ _ := nomatch i.2
      map_update_smul' _ i _ _ := nomatch i.2 }
    quantity q := nomatch q }
  property _ := by
    change (TensorProduct.comm ℂ ℂ ℂ).toLinearMap = LinearMap.id
    apply TensorProduct.ext'
    intro x y
    apply (TensorProduct.lid ℂ ℂ).injective
    exact mul_comm y x

/-- 補題14.6a の実テンソル積の判別。実部と虚部の積は左辺で 1、右辺で 0 になる。 -/
theorem one_tmul_I_ne_I_tmul_one :
    (1 : ℂ) ⊗ₜ[ℝ] Complex.I ≠ Complex.I ⊗ₜ[ℝ] (1 : ℂ) := by
  intro h
  have e := congrArg (TensorProduct.lid ℝ ℝ)
    (congrArg (TensorProduct.map Complex.reLm Complex.imLm) h)
  simp at e

/-- 制限した複素直線上で実部と虚部を使うため、環射による作用を通常の実作用に移す。 -/
private def toComplex : carrier ℝ (ModuleCat.of ℂ ℂ) →ₗ[ℝ] ℂ where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' r z := (Algebra.smul_def r (show ℂ from z)).symm

/-- 補題14.6a の反例。複素数上のモデルを実数上に制限すると、
二つの出力を持つ元の Law は純テンソル i ⊗ 1 で破れる。 -/
theorem swap_fails_after_restriction :
    ¬ ((exchanged ℝ).law ()).holds (restrict ℝ complexModel.obj) := by
  intro h
  let E := carrier ℝ (ModuleCat.of ℂ ℂ)
  change (TensorProduct.comm ℝ E E).toLinearMap = LinearMap.id at h
  let x : E := (1 : ℂ)
  let y : E := Complex.I
  have e : x ⊗ₜ[ℝ] y = y ⊗ₜ[ℝ] x := DFunLike.congr_fun h (y ⊗ₜ[ℝ] x)
  have h' := congrArg (TensorProduct.map toComplex toComplex) e
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul] at h'
  exact one_tmul_I_ne_I_tmul_one h'

/-- 制限した構造は、同じ表示を実数上で読むモデル圏の対象条件を満たさない。 -/
theorem excluded_model :
    ¬ modelsProperty (exchanged ℝ) ℝ (restrict ℝ complexModel.obj) :=
  fun h => swap_fails_after_restriction (h ())

end SHIGURE.Transport.Multilinear.Constant
