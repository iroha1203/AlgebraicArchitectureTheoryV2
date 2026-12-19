import Formal.SHIGURE.Part5.Transport.MixedDelta
import Formal.SHIGURE.Part5.Transport.MixedWhisker
import Formal.SHIGURE.Part5.Transport.MixedScalar

/-!
# 命題14.6c　混合合成の分解

## Implementation notes

二段の変更の中間で係数変更と翻訳の順を交換し、二つの翻訳と
二つの係数変更をそれぞれまとめる。全体を一度に比較した結果に一致する。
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

/-- 混合合成の標準比較を、交換・翻訳の合成・係数変更の塔に分解する。 -/
theorem compose_eq (c : B ⟶ C) :
    let F := Relative.left i q A
    let G := coefficientChange Q b
    let H := Relative.left j w B
    let K := coefficientChange W c
    let D := Relative.left j w A
    let E := coefficientChange W b
    compose i j q w b c =
      (Functor.associator (F ⋙ G) H K).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator F G H) K ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft F (delta j q w b).symm) K ≪≫
      Functor.isoWhiskerRight (Functor.associator F D E).symm K ≪≫
      Functor.associator (F ⋙ D) E K ≪≫
      Functor.isoWhiskerRight (composite i j q w A) (E ⋙ K) ≪≫
      Functor.isoWhiskerLeft (Relative.left (j.comp i) w A) (modelScalarTower W b c) := by
  dsimp only
  let f := Relative.adjunction i q A
  let g := adjunction Q q b
  let h := Relative.adjunction j w B
  let k' := adjunction W w c
  let d := Relative.adjunction j w A
  let e := adjunction W w b
  rw [compose_eq_canonical]
  rw [delta_eq,composite_eq,scalar_comp W w]
  simp only [mixed_eq]
  rw [canonical_assoc (f.comp g) h k',canonical_assoc f g h,canonical_assoc f d e,
    canonical_assoc (f.comp d) e k',canonical_symm,canonical_symm,canonical_symm,
    before f,after _ _ _ k',after _ _ _ k',after _ _ _ k',after _ _ _ (e.comp k'),
    before (Relative.adjunction (j.comp i) w A)]
  simp only [f,g,h,k',d,e,canonical_trans]

end SHIGURE.Transport.Multilinear.Mixed
