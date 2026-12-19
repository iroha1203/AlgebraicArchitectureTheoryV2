import Formal.SHIGURE.Part5.Transport.MixedUnit

/-!
# 命題14.6c　解釈による葉の計算

## Implementation notes

関手の一致から来る等式の輸送は、担体をもとの型に同定できる場合に元を固定する。
単位についての特徴づけをこの同定で読み、合成比較が入れ子の葉を一つの葉に送ることを示す。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q W : SemanticChanges.TensorTheory.Presentation k}
  {A B C : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (j : SemanticChanges.TensorTheory.Interpretation Q W)
  (p : SingleOutput P) (q : SingleOutput Q) (w : SingleOutput W) (b : A ⟶ B)

/-- 引き戻しは射の成分を翻訳した sort で読む。 -/
theorem pull_map {M N : Models Q A} (f : M ⟶ N) (s) (x : M.obj.carrier (i.onSort s)) :
    ((modelPullback i A).map f).hom.onSort s x = f.hom.onSort (i.onSort s) x := rfl

/-- 二つの解釈を経た標準比較の作用を任意の終点の単位で計算する。 -/
theorem nested {F : Models P A ⥤ Models W A} {G : Models W A ⥤ Models P A}
    (d : F ⊣ G) (e : modelPullback j A ⋙ modelPullback i A = G)
    (M : Models P A) (s) (x : M.obj.carrier s)
    (y : (F.obj M).obj.carrier (j.onSort (i.onSort s)))
    (hy : HEq ((d.unit.app M).hom.onSort s x) y) :
    ((canonical ((Relative.adjunction i q A).comp (Relative.adjunction j w A)) d e).hom.app M).hom.onSort
      (j.onSort (i.onSort s))
      (Relative.image j ((Relative.left i q A).obj M) (i.onSort s) (Relative.image i M s x)) = y := by
  have h := canonical_comp_apply (Relative.adjunction i q A) (Relative.adjunction j w A)
    d e M s x y hy
  rw [pull_map,pull_map,pull_map,Relative.unit_apply,Relative.unit_apply] at h
  exact h

/-- 合成比較を右随伴の一致から計算する。 -/
theorem composite_eq (A : CommAlgCat.{u} k) : composite i j q w A =
    canonical ((Relative.adjunction i q A).comp (Relative.adjunction j w A))
      (Relative.adjunction (j.comp i) w A) (modelPullback_comp i j A) := rfl

/-- 構成14.6b の二段の解釈では内側と外側の葉を直接の葉に移す。 -/
theorem composite_apply (M : Models P A) (s) (x : M.obj.carrier s) :
    ((composite i j q w A).hom.app M).hom.onSort (j.onSort (i.onSort s))
      (Relative.image j ((Relative.left i q A).obj M) (i.onSort s) (Relative.image i M s x)) =
        Relative.image (j.comp i) M s x := by
  rw [composite_eq]
  exact nested i j q w (Relative.adjunction (j.comp i) w A) (modelPullback_comp i j A)
    M s x (Relative.image (j.comp i) M s x) (heq_of_eq (Relative.unit_apply (j.comp i) w M s x))

/-- 恒等解釈の比較を右随伴の一致から計算する。 -/
theorem identity_eq (A : CommAlgCat.{u} k) : identity P p A =
    canonical (Relative.adjunction _ p A) Adjunction.id (modelPullback_identity P A) := rfl

/-- 恒等解釈の比較は葉のラベルを返す。 -/
theorem identity_apply (M : Models P A) (s) (x : M.obj.carrier s) :
    ((identity P p A).hom.app M).hom.onSort s
      (Relative.image (SemanticChanges.TensorTheory.Interpretation.identity P) M s x) = x := by
  rw [identity_eq]
  exact canonical_apply (Relative.adjunction _ p A) Adjunction.id (modelPullback_identity P A)
    M s x x HEq.rfl

end SHIGURE.Transport.Multilinear.Mixed
