import Formal.SHIGURE.Part5.Transport.TensorConstraint

/-!
# 定理14.2　指定部分加群の翻訳に使う線形項の係数変更

## Implementation notes

第4章のテンソル式と第7章の入力の並べ替えを、直積を含む項の帰納法で結ぶ。
係数が 1 の純テンソルでは、対を作るときに各成分で同じ入力を使える。
この計算を線形写像の等式に拡張し、核や像の比較に必要な線形結合も扱う。
-/

open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure

variable {k : Type u} [CommRing k] {S T : Signature.{u}}
  {σ : S.SortType → T.SortType} {X Y : Space S T}

/-- 定理14.2 の項の比較を生成元上で計算する。指定包含の単射性は
係数変更後の図式を構成するために使う。 -/
private theorem Term.eval_change_unit (R : Type u) [CommRing R] [Algebra k R]
    (A : Diagrams k T) (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (f : Term k σ X Y) (x : X.module σ A) :
    Y.extend R σ A h ((1 : R) ⊗ₜ[k] f.eval A x) =
      (f.change (algebraMap k R)).eval (extendTensorAt R A h)
        (X.extend R σ A h ((1 : R) ⊗ₜ[k] x)) := by
  induction f with
  | rename Γ =>
    exact DFunLike.congr_fun
      (tensor_inputs_change (S := S) (R := R) A.toTensorStructure σ Γ _ rfl).symm
      ((1 : R) ⊗ₜ[k] x)
  | @expr X Y e =>
    have he := DFunLike.congr_fun
      (eval_mapScalars_eq_extendShapeMap (R := R) A.toTensorStructure e)
      (shapeBaseChange A.toTensorStructure X ((1 : R) ⊗ₜ[k] x))
    exact (extendShapeMap_unit (R := R) A.toTensorStructure (X := X) (Y := Y)
      (e.eval A.toTensorStructure) x).symm.trans he.symm
  | fst | snd => rfl
  | pair f g hf hg => exact Prod.ext (hf x) (hg x)
  | comp g f hg hf =>
    exact (hg (f.eval A x)).trans
      (congrArg ((g.change (algebraMap k R)).eval (extendTensorAt R A h)) (hf x))
  | add f g hf hg =>
    simp only [Term.eval, Term.change, LinearMap.add_apply, TensorProduct.tmul_add,
      map_add, hf, hg]
  | smul r f hf =>
    simp only [Term.eval, Term.change, LinearMap.smul_apply, ← TensorProduct.smul_tmul]
    rw [Algebra.smul_def, mul_one, ← hf x, ← map_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]

/-- 定理14.2 の線形項の比較。指定した係数変更で部分操作の定義域の包含が
単射性を保つとき、変更先の図式で項を再評価して得る写像と元の写像の係数拡張を
`Space.extend` が結ぶ。 -/
theorem Term.eval_change (R : Type u) [CommRing R] [Algebra k R]
    (A : Diagrams k T) (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))
    (f : Term k σ X Y) :
    (Y.extend R σ A h).toLinearMap.comp ((f.eval A).baseChange R) =
      ((f.change (algebraMap k R)).eval (extendTensorAt R A h)).comp
        (X.extend R σ A h).toLinearMap := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r x =>
    have hr : r ⊗ₜ[k] x = r • ((1 : R) ⊗ₜ[k] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul]
    exact congrArg (r • ·) (f.eval_change_unit R A h x)

end SHIGURE.Transport.TensorClause
