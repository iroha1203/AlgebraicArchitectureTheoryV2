import Formal.SHIGURE.Part5.Transport.MixedWhisker
import Formal.SHIGURE.Part5.Transport.MixedDelta

/-!
# 命題14.6c　二つの解釈と係数変更

## Implementation notes

解釈を一度合成してから係数と交換する経路と、二度の交換によって
係数を先に移す経路を比較する。全ての結合子を明示してから、右随伴の
一致に由来する比較だけの合成に直す。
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

/-- 解釈の合成比較と係数変更の正方形の整合性。 -/
theorem delta_composite :
    Functor.isoWhiskerRight (composite i j q w A) (coefficientChange W b) ≪≫
      delta (j.comp i) p w b ≪≫
      Functor.isoWhiskerLeft (coefficientChange P b) (composite i j q w B).symm =
    Functor.associator (Relative.left i q A) (Relative.left j w A) (coefficientChange W b) ≪≫
      Functor.isoWhiskerLeft (Relative.left i q A) (delta j q w b) ≪≫
      (Functor.associator (Relative.left i q A) (coefficientChange Q b) (Relative.left j w B)).symm ≪≫
      Functor.isoWhiskerRight (delta i p q b) (Relative.left j w B) ≪≫
      Functor.associator (coefficientChange P b) (Relative.left i q B) (Relative.left j w B) := by
  let a := Relative.adjunction i q A
  let d := Relative.adjunction j w A
  let a' := Relative.adjunction i q B
  let d' := Relative.adjunction j w B
  let l := adjunction P p b
  let m := adjunction Q q b
  let n := adjunction W w b
  rw [composite_eq,composite_eq,delta_eq,delta_eq,delta_eq]
  simp only [mixed_eq]
  rw [canonical_assoc a d n,canonical_assoc a m d',canonical_assoc l a' d',
    canonical_symm,canonical_symm,after _ _ _ n,before l,before a,after _ _ _ d']
  simp only [a,d,a',d',l,m,n,canonical_trans]

/-- 恒等解釈を係数変更と交換することは両側の単位比較を介することと同じ。 -/
theorem delta_identity :
    delta (SemanticChanges.TensorTheory.Interpretation.identity P) p p b ≪≫
      Functor.isoWhiskerLeft (coefficientChange P b) (identity P p B) ≪≫
      Functor.rightUnitor (coefficientChange P b) =
    Functor.isoWhiskerRight (identity P p A) (coefficientChange P b) ≪≫
      Functor.leftUnitor (coefficientChange P b) := by
  let l := adjunction P p b
  rw [identity_eq,identity_eq,delta_eq]
  simp only [mixed_eq]
  rw [canonical_right l,canonical_left l,before l,after _ _ _ l]
  simp only [l,canonical_trans]

end SHIGURE.Transport.Multilinear.Mixed
