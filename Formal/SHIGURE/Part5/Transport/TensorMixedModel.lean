import Formal.SHIGURE.Part5.Transport.TensorMixedTerm

/-!
# 定理14.2　異なる四つの sort 上の整数モデル

## Implementation notes

位置の同型を用いて二変数の積を与える。これにより入力の順番を明示できる。
p の宣言は部分操作であり、その定義域として全体を選ぶ。
-/

open scoped TensorProduct
noncomputable section
namespace SHIGURE.Transport.TensorClause.Mixed
open TensorRealization TensorDomainStructure

/-- 四つの担体はすべて整数。 -/
def carriers (_ : Fin 4) : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- 変数の配置だけを使うためのテンソル構造。 -/
private def frame : TensorStructure ℤ target where
  carrier := carriers
  total _ := 0
  quantity q := Empty.elim q

/-- 一つの変数を持つ入力の整数への評価。 -/
def single (s : Fin 4) : InputTensor ℤ carriers [s] ≃ₗ[ℤ] ℤ :=
  singleArgumentEquiv carriers s

/-- 二変数の位置を合わせる。 -/
def combine (s : Fin 4) :
    (InputTensor ℤ carriers [s] ⊗[ℤ] InputTensor ℤ carriers [2]) ≃ₗ[ℤ]
      InputTensor ℤ carriers [s,2] :=
  combineArgumentsEquiv frame (two s 2) (two_sorts s 2)

/-- 二変数の入力に対する整数の積。 -/
def productMap : InputTensor ℤ carriers [1,2] →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    ((TensorProduct.map (single 1).toLinearMap (single 2).toLinearMap).comp (combine 1).symm.toLinearMap)

/-- 原始操作 m は積、p は一つの入力をそのまま返す。 -/
def model : Diagrams ℤ target where
  carrier := carriers
  total _ := PiTensorProduct.lift.symm productMap
  quantity q := Empty.elim q
  rel r := Empty.elim r
  dom _ := ⊤
  partialValue _ := (single 0).toLinearMap.comp (⊤ : Submodule ℤ (InputTensor ℤ carriers [0])).subtype

/-- p の値と別の引数から、翻訳先の演算 m が与える積を計算する。 -/
theorem multiply_apply (y : ℤ) (z : InputTensor ℤ carriers [2]) :
    multiply.eval model.toTensorStructure (y ⊗ₜ[ℤ] z) = y * single 2 z := by
  change PiTensorProduct.lift (PiTensorProduct.lift.symm productMap)
    (combine 1 ((single 1).symm y ⊗ₜ[ℤ] z)) = _
  rw [LinearEquiv.apply_symm_apply]
  change TensorProduct.lid ℤ ℤ (TensorProduct.map (single 1).toLinearMap (single 2).toLinearMap
    ((combine 1).symm (combine 1 ((single 1).symm y ⊗ₜ[ℤ] z)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

/-- 入力と値を同時に並列化したグラフを、全域で計算できる線形写像と照合する。 -/
theorem parallel_graph :
    (Constraint.tensor (.graph ()) (diagonal (S := source) (T := target) names.onSort
      (.arguments [(2 : Fin 4)]))).eval model =
    LinearMap.range (LinearMap.id.prod (TensorProduct.map (single 0).toLinearMap
      (LinearMap.id : InputTensor ℤ carriers [2] →ₗ[ℤ] _))) := by
  rw [Constraint.eval, diagonal_eval]
  exact tensorPairs_diagonal (single 0).toLinearMap

end SHIGURE.Transport.TensorClause.Mixed
