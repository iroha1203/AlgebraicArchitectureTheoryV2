import Formal.SHIGURE.Part5.Transport.TensorClauseMaps

/-!
# 定理14.2　グラフによるテンソル理論解釈の引き戻し関手

## Implementation notes

部分操作の値の一意性は、引き戻す図式の各対象でだけ必要になる。
このため任意の添字圏からの関手を受け取り、その対象ごとに機能性を指定する。
射の保存条件を別に課すと元の意味圏の射を取りこぼすので、全ての射について
翻訳したグラフの保存から定義域の因子化と値の可換性を同時に取り出す。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorDomainStructure

variable {k : Type u} [CommRing k] {S T : Signature.{u}}
  {i : SemanticChanges.TensorTheory.Substitution k S T} (d : Translation i)

section Arrows

variable {A B : Diagrams k T} (f : A ⟶ B)
  (hA : ∀ p, Function.Injective (project ((d.graph p).eval A)))
  (hB : ∀ p, Function.Injective (project ((d.graph p).eval B)))

/-- 引き戻しの射を作るための部分操作の保存則。翻訳先で値グラフの点を送る。 -/
theorem Translation.map_partial (p : S.Partial) (x : (d.reduct A hA).dom p) :
    let g := (SemanticChanges.TensorTheory.pullback i).map (forgetHom f)
    ∃ hx : inputMap g (S.partialArity p).inputs x.val ∈ (d.reduct B hB).dom p,
      (d.reduct B hB).partialValue p ⟨_,hx⟩ =
        g.onSort (S.partialArity p).output ((d.reduct A hA).partialValue p x) := by
  intro g
  have hx : (x.val, (d.reduct A hA).partialValue p x) ∈
      valueGraph ((d.reduct A hA).dom p) ((d.reduct A hA).partialValue p) := ⟨x,rfl⟩
  rw [d.reduct_graph] at hx
  apply (mem_graph _ _ _ _).mp
  rw [d.reduct_graph]
  exact (d.graph p).map_mem f hx

/-- 設定14.1 の引き戻しの射。全域操作と量には第7章の引き戻しを使う。 -/
def Translation.map : d.reduct A hA ⟶ d.reduct B hB := by
  let g := (SemanticChanges.TensorTheory.pullback i).map (forgetHom f)
  have rel (r : S.Rel) (x : (d.reduct A hA).rel r) :
      inputMap g (S.relInputs r) x.val ∈ (d.reduct B hB).rel r :=
    (d.rel r).map_mem f x.property
  have dom (p : S.Partial) (x : (d.reduct A hA).dom p) :
      inputMap g (S.partialArity p).inputs x.val ∈ (d.reduct B hB).dom p :=
    (d.map_partial f hA hB p x).choose
  refine homOfLinearMaps g rel dom ?_
  intro p x
  exact (d.map_partial f hA hB p x).choose_spec.symm

/-- 引き戻した射の各成分は、翻訳された sort での元の射である。 -/
theorem Translation.map_onSort (s : S.SortType) :
    (d.map f hA hB).val s = f.val (i.onSort s) := rfl

end Arrows

variable {C : Type v} [Category.{w} C] (F : C ⥤ Diagrams k T)
  (h : ∀ a p, Function.Injective (project ((d.graph p).eval (F.obj a))))

/-- 定理14.2 の引き戻し関手。グラフが各対象で値を一意に定める任意の図式に作用する。 -/
def Translation.pullback : C ⥤ Diagrams k S where
  obj a := d.reduct (F.obj a) (h a)
  map {a b} f := d.map (F.map f) (h a) (h b)
  map_id a := by
    rw [F.map_id]
    exact TensorDomainStructure.hom_ext fun _ => rfl
  map_comp f g := by
    rw [F.map_comp]
    exact TensorDomainStructure.hom_ext fun _ => rfl

/-- 引き戻した図式の射を sort ごとに読む計算則。係数変更との自然性の比較に使う。 -/
theorem Translation.pullback_map_onSort {a b : C} (f : a ⟶ b) (s : S.SortType) :
    ((d.pullback F h).map f).val s = (F.map f).val (i.onSort s) :=
  d.map_onSort (F.map f) (h a) (h b) s

end SHIGURE.Transport.TensorClause
