import Formal.SHIGURE.Part5.Transport.MixedInterpretations
import Formal.SHIGURE.Part5.Transport.MixedScalar

/-!
# 命題14.6c　一つの解釈と二つの係数変更

## Implementation notes

第7章の合成比較と単位比較そのものに対して、係数を合成して一度交換する場合と
個別に交換する場合の一致を証明する。比較の向きは左随伴を適用する順序で記す。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  {A B C : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (p : SingleOutput P) (q : SingleOutput Q) (b : A ⟶ B)

/-- 係数変更の合成との整合性。第7章の塔を先に縮めても後に縮めても一致する。 -/
theorem delta_tower (c : B ⟶ C) :
    Functor.associator (Relative.left i q A) (coefficientChange Q b) (coefficientChange Q c) ≪≫
      Functor.isoWhiskerLeft (Relative.left i q A) (modelScalarTower Q b c) ≪≫
      delta i p q (b ≫ c) =
    Functor.isoWhiskerRight (delta i p q b) (coefficientChange Q c) ≪≫
      Functor.associator (coefficientChange P b) (Relative.left i q B) (coefficientChange Q c) ≪≫
      Functor.isoWhiskerLeft (coefficientChange P b) (delta i p q c) ≪≫
      (Functor.associator (coefficientChange P b) (coefficientChange P c) (Relative.left i q C)).symm ≪≫
      Functor.isoWhiskerRight (modelScalarTower P b c) (Relative.left i q C) := by
  let a := Relative.adjunction i q A
  let d := Relative.adjunction i q B
  let e := Relative.adjunction i q C
  let l := adjunction P p b
  let m := adjunction P p c
  let n := adjunction Q q b
  let o := adjunction Q q c
  rw [scalar_comp Q q,scalar_comp P p,delta_eq,delta_eq,delta_eq]
  simp only [mixed_eq]
  rw [canonical_assoc a n o,canonical_assoc l d o,canonical_assoc l m e,
    canonical_symm,before a,after _ _ _ o,before l,after _ _ _ e]
  simp only [a,d,e,l,m,n,o,canonical_trans]

/-- 係数を恒等射で変更したときの整合性。 -/
theorem delta_id (A : CommAlgCat.{u} k) :
    delta i p q (𝟙 A) ≪≫
      Functor.isoWhiskerRight (modelScalarUnit P A) (Relative.left i q A) ≪≫
      Functor.leftUnitor (Relative.left i q A) =
    Functor.isoWhiskerLeft (Relative.left i q A) (modelScalarUnit Q A) ≪≫
      Functor.rightUnitor (Relative.left i q A) := by
  let a := Relative.adjunction i q A
  rw [scalar_id P p,scalar_id Q q,delta_eq]
  simp only [mixed_eq]
  rw [canonical_right a,canonical_left a,before a,after _ _ _ a]
  simp only [a,canonical_trans]

end SHIGURE.Transport.Multilinear.Mixed
