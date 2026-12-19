import Formal.SHIGURE.Part5.Transport.MixedOperation

/-!
# 命題14.6c　右随伴の交換

## Implementation notes

二通りに得たモデルの担体は定義上同じであり、その間の恒等写像が演算を保つ。
第7章の実際の引き戻しと補題14.6a の制限を比較する。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  {A B C : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (p : SingleOutput P) (q : SingleOutput Q) (b : A ⟶ B)

/-- 制限を二度行っても合成で制限しても同じモデルと射を得る。 -/
theorem restriction_comp (c : B ⟶ C) :
    restriction P c p ⋙ restriction P b p = restriction P (b ≫ c) p := by
  rfl

/-- 恒等射に沿う制限は恒等関手。 -/
theorem restriction_id (A : CommAlgCat.{u} k) : restriction P (𝟙 A) p = 𝟭 _ := by
  rfl

/-- 翻訳の後に制限する関手から、制限の後に翻訳する関手への比較。 -/
def across (M : Models Q B) :
    (modelPullback i B ⋙ restriction P b p).obj M ⟶
      (restriction Q b q ⋙ modelPullback i A).obj M := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  have e : (algebraMap A B).comp (algebraMap k A) = algebraMap k B :=
    RingHom.ext fun x => b.hom.commutes x
  exact ObjectProperty.homMk {
    onSort := fun _ => LinearMap.id
    preservesTotal := fun f x => by
      have h := operation_restrict M.obj i.onSort (P.signature.totalArity f)
        ((i.total f).mapScalars (algebraMap k A)) x
      rw [RealizationFamilies.tensorExpression_mapScalars_comp,e] at h
      exact h.symm
    preservesQuantity := fun f x => by
      have h := operation_restrict M.obj i.onSort (P.signature.quantityArity f)
        ((i.quantity f).mapScalars (algebraMap k A)) x
      rw [RealizationFamilies.tensorExpression_mapScalars_comp,e] at h
      exact h.symm }

/-- モデルの一致を担体と全ての演算で判定する。 -/
private theorem same {M N : Models P A} (hc : M.obj.carrier = N.obj.carrier)
    (ht : HEq M.obj.total N.obj.total) (hq : HEq M.obj.quantity N.obj.quantity) : M = N := by
  obtain ⟨⟨_,_,_⟩,_⟩ := M
  obtain ⟨⟨_,_,_⟩,_⟩ := N
  dsimp only at hc ht hq
  cases hc
  cases ht
  cases hq
  rfl

/-- 交換の両側のモデルは等しい。 -/
theorem same_model (M : Models Q B) :
    (modelPullback i B ⋙ restriction P b p).obj M =
      (restriction Q b q ⋙ modelPullback i A).obj M := by
  apply same
  · rfl
  · apply heq_of_eq
    funext f
    exact MultilinearMap.ext ((across i p q b M).hom.preservesTotal f)
  · apply heq_of_eq
    funext f
    exact MultilinearMap.ext ((across i p q b M).hom.preservesQuantity f)

/-- モデル圏の射の一致を成分で判定する。 -/
private theorem same_map {M N M' N' : Models P A} (e : M = M') (d : N = N')
    {f : M ⟶ N} {g : M' ⟶ N'} (h : HEq f.hom.onSort g.hom.onSort) : HEq f g := by
  subst M' N'
  exact heq_of_eq (ObjectProperty.hom_ext _ (TensorStructure.Hom.ext (eq_of_heq h)))

/-- 命題14.6c の右随伴の正方形は厳密に可換。 -/
theorem square :
    modelPullback i B ⋙ restriction P b p = restriction Q b q ⋙ modelPullback i A :=
  Functor.hext (same_model i p q b)
    (fun M N _ => same_map (same_model i p q b M) (same_model i p q b N) HEq.rfl)

/-- 右随伴の正方形の自然同型。 -/
def exchange :
    modelPullback i B ⋙ restriction P b p ≅ restriction Q b q ⋙ modelPullback i A :=
  eqToIso (square i p q b)

/-- 交換の自然同型は関手の等式による輸送である。 -/
theorem exchange_eq : exchange i p q b = eqToIso (square i p q b) := rfl

end SHIGURE.Transport.Multilinear.Mixed
