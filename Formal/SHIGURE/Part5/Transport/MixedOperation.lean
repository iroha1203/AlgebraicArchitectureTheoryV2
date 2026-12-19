import Formal.SHIGURE.Part5.Transport.ScalarLaws

/-!
# 命題14.6c　翻訳操作とスカラー制限

## Implementation notes

代入された式の入力を実際の変数位置の並べ替えを使って計算する。
スカラー制限と引き戻しでは元の集合が変わらない。補題14.6a の比較を
純テンソルで計算して、二つの順序で構造の演算が同じになることを示す。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {σ τ : Signature.{u}}

/-- 第7章の代入で得る演算は、並べ替えた入力での式の評価である。 -/
theorem operation_apply (M : TensorStructure R τ) (f : σ.SortType → τ.SortType)
    (a : Arity σ.SortType)
    (p : TensorExpression R τ (.arguments (a.inputs.map f)) (.sort (f a.output)))
    (x : ∀ i : TensorPosition a.inputs, M.carrier (f i.1)) :
    SemanticChanges.TensorTheory.operation M f a p x =
      p.eval M (PiTensorProduct.tprod R (renameArguments M f a.inputs x)) := by
  change p.eval M (renamedArgumentsEquiv M f a.inputs _) = _
  exact congrArg (p.eval M) (renamedArgumentsEquiv_tprod (S := σ) M f a.inputs x)

/-- 各入力位置の読み替えはスカラー制限で変化しない。 -/
theorem rename_restrict (M : TensorStructure S τ) (f : σ.SortType → τ.SortType)
    (Γ : List σ.SortType) (x : ∀ i : TensorPosition Γ, M.carrier (f i.1)) :
    (fun j : TensorPosition (Γ.map f) =>
      (show M.carrier j.1 from renameArguments (restrict R M) f Γ x j)) =
        renameArguments M f Γ x := by
  funext j
  obtain ⟨⟨s,w⟩,rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  rw [TensorPosition.mapEquiv_apply]
  exact (renameArguments_mapSorts (S := σ) (restrict R M) f w x).trans
    (renameArguments_mapSorts (S := σ) M f w x).symm

/-- 単一出力の代入式で、スカラー制限と翻訳が元の上で交換する。 -/
theorem operation_restrict (M : TensorStructure S τ) (f : σ.SortType → τ.SortType)
    (a : Arity σ.SortType)
    (p : TensorExpression R τ (.arguments (a.inputs.map f)) (.sort (f a.output)))
    (x : ∀ i : TensorPosition a.inputs, M.carrier (f i.1)) :
    SemanticChanges.TensorTheory.operation (restrict R M) f a p x =
      SemanticChanges.TensorTheory.operation M f a (p.mapScalars (algebraMap R S)) x := by
  rw [operation_apply,operation_apply]
  have e := eval_compare M p (PiTensorProduct.tprod R (renameArguments (restrict R M) f a.inputs x))
  rw [compare_sort,compare_arguments,rename_restrict] at e
  exact e

end SHIGURE.Transport.Multilinear.Mixed
