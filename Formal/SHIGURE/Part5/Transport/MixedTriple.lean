import Formal.SHIGURE.Part5.Transport.MixedInterpretations

/-!
# 命題14.6c　三つの解釈の比較

## Implementation notes

生の解釈には括弧を付ける二通りの方法がある。第7章の実際の引き戻しの
合成を比較することで、両者に対応する左随伴の終点を同定する。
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

variable (A : CommAlgCat.{u} k) {Z : SemanticChanges.TensorTheory.Presentation k}
    (l : SemanticChanges.TensorTheory.Interpretation W Z) (z : SingleOutput Z)

/-- 三つの翻訳を合成すると、括弧の位置にかかわらず引き戻しが一致する。 -/
theorem reassociate :
    modelPullback (l.comp (j.comp i)) A = modelPullback ((l.comp j).comp i) A := by
  rw [← modelPullback_comp,← modelPullback_comp,← modelPullback_comp,← modelPullback_comp]
  rfl

/-- 三つの解釈を先頭から束ねても、末尾から束ねても同じ比較になる。 -/
theorem triple :
    Functor.isoWhiskerRight (composite i j q w A) (Relative.left l z A) ≪≫
      composite (j.comp i) l w z A ≪≫
      canonical (Relative.adjunction (l.comp (j.comp i)) z A)
        (Relative.adjunction ((l.comp j).comp i) z A) (reassociate i j A l) =
    Functor.associator (Relative.left i q A) (Relative.left j w A) (Relative.left l z A) ≪≫
      Functor.isoWhiskerLeft (Relative.left i q A) (composite j l w z A) ≪≫
      composite i (l.comp j) q z A := by
  let a := Relative.adjunction i q A
  let d := Relative.adjunction j w A
  let e := Relative.adjunction l z A
  rw [composite_eq,composite_eq,composite_eq,composite_eq,canonical_assoc a d e,
    after _ _ _ e,before a]
  simp only [a,d,e,canonical_trans]

/-- 解釈の左に恒等射を置いたときの比較。 -/
theorem start :
    let u := SemanticChanges.TensorTheory.Interpretation.identity P
    let h : modelPullback (i.comp u) A = modelPullback i A := by
      rw [← modelPullback_comp,modelPullback_identity]
      rfl
    composite u i p q A ≪≫
      canonical (Relative.adjunction (i.comp u) q A) (Relative.adjunction i q A) h =
    Functor.isoWhiskerRight (identity P p A) (Relative.left i q A) ≪≫
      Functor.leftUnitor (Relative.left i q A) := by
  intro u h
  let a := Relative.adjunction i q A
  rw [composite_eq,identity_eq,canonical_left a,after _ _ _ a]
  simp only [a,u,canonical_trans]

/-- 解釈の右に恒等射を置いたときの比較。 -/
theorem finish :
    let u := SemanticChanges.TensorTheory.Interpretation.identity Q
    let h : modelPullback (u.comp i) A = modelPullback i A := by
      rw [← modelPullback_comp,modelPullback_identity]
      rfl
    composite i u q q A ≪≫
      canonical (Relative.adjunction (u.comp i) q A) (Relative.adjunction i q A) h =
    Functor.isoWhiskerLeft (Relative.left i q A) (identity Q q A) ≪≫
      Functor.rightUnitor (Relative.left i q A) := by
  intro u h
  let a := Relative.adjunction i q A
  rw [composite_eq,identity_eq,canonical_right a,before a]
  simp only [a,u,canonical_trans]

end SHIGURE.Transport.Multilinear.Mixed
