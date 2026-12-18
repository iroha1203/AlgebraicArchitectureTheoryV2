import Formal.SHIGURE.Part5.Transport.ScalarHom

/-!
# 補題14.6a　スカラー制限とテンソル語の比較

## Implementation notes

実際の比較を、係数 1 で拡張に入れてから余単位で戻す写像として構成する。
この表示により第4章の式の係数拡張と第6章の式の自然性を全ての構文に使える。
-/

open CategoryTheory SHIGURE.TensorRealization
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear
variable (R : Type u) {S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {σ : Signature.{u}} (B : TensorStructure S σ)

/-- テンソル語の比較。終域は S でテンソル積を取ってからスカラー制限する。 -/
def compare (X : TensorShape σ.SortType) :
    X.module (restrict R B) →ₗ[R] carrier R (X.module B) :=
  linear _ _ ((X.mapSorts (collapse R B).onSort).comp
    (shapeBaseChange (restrict R B) X).toLinearMap)

/-- 比較は入力に係数 1 を付けて余単位を適用する。 -/
theorem compare_apply (X : TensorShape σ.SortType) (x : X.module (restrict R B)) :
    compare R B X x = X.mapSorts (collapse R B).onSort
      (shapeBaseChange (restrict R B) X ((1 : S) ⊗ₜ[R] x)) := rfl

/-- 単位対象の比較は元の環射。 -/
theorem compare_unit (x : R) : compare R B .unit x = algebraMap R S x := by
  rw [compare_apply,shapeBaseChange_unit]
  exact (Algebra.smul_def x (1 : S)).trans (mul_one _)

/-- 単一出力では比較は恒等写像。 -/
theorem compare_sort (s : σ.SortType) (x : (restrict R B).carrier s) :
    compare R B (.sort s) x = x := by
  exact one_smul S (show B.carrier s from x)

/-- 純テンソルは同じ各入力からなる S 上の純テンソルに移る。 -/
theorem compare_arguments (Γ : List σ.SortType)
    (x : ∀ i : TensorPosition Γ, (restrict R B).carrier i.1) :
    compare R B (.arguments Γ) (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod S (fun i : TensorPosition Γ => (show B.carrier i.1 from x i)) := by
  rw [compare_apply]
  rw [shapeBaseChange,TensorShape.mapSorts]
  erw [inputTensorBaseChange_unit_tprod R (restrict R B).carrier S Γ x, PiTensorProduct.map_tprod]
  exact congrArg (PiTensorProduct.tprod S (s := fun i : TensorPosition Γ => B.carrier i.1)) (funext fun i => one_smul S
    (show B.carrier i.1 from x i))

/-- 比較と二つの語のテンソル積。 -/
theorem compare_tensor (X Y : TensorShape σ.SortType)
    (x : X.module (restrict R B)) (y : Y.module (restrict R B)) :
    compare R B (.tensor X Y) (x ⊗ₜ[R] y) =
      (show X.module B from compare R B X x) ⊗ₜ[S] (show Y.module B from compare R B Y y) := by
  rw [compare_apply,shapeBaseChange_tensor_tmul,TensorShape.mapSorts]
  exact TensorProduct.map_tmul _ _ _ _

end SHIGURE.Transport.Multilinear
