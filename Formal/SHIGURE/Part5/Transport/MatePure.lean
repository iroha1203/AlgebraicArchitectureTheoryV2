import Formal.SHIGURE.Part5.Transport.MateMixed

/-!
# 設定15.1　解釈と係数変更の正方形

## Implementation notes

理論の範囲を補題14.6a に限定する。解釈と係数を一方ずつ変える底射から可換正方形を作り、各辺の制限を計算する。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Beck
open Multilinear Multilinear.Mixed Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  {A B : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (p : SingleOutput P) (q : SingleOutput Q) (b : A ⟶ B)

/-- 理論と係数を指定した混合底の対象。 -/
abbrev corner (p : SingleOutput P) (A : CommAlgCat.{u} k) : Base k :=
  (⟨P, p⟩, A)

/-- 係数だけを変える辺。 -/
def scalar : corner p A ⟶ corner p B :=
  ⟨𝟙 _, b⟩

/-- 解釈だけを変える辺。 -/
def interpret (A : CommAlgCat.{u} k) : corner p A ⟶ corner q A :=
  ⟨ObjectProperty.homMk i.arrow, 𝟙 _⟩

/-- 設定15.1 の底の可換性。 -/
theorem commute :
    scalar p b ≫ interpret i p q B = interpret i p q A ≫ scalar q b := by
  apply CategoryTheory.Prod.hom_ext
  · change 𝟙 _ ≫ (interpret i p q B).1 = (interpret i p q B).1 ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  · change b ≫ 𝟙 _ = 𝟙 _ ≫ b
    rw [Category.comp_id, Category.id_comp]

/-- 補題14.6a の右随伴。 -/
theorem scalar_pull : restriction P b p = pull (scalar p b) := by
  change _ = restriction P b p ⋙
    modelPullback (SemanticChanges.TensorTheory.Interpretation.identity P) A
  rw [modelPullback_identity, Functor.comp_id]

/-- 構成14.6b の右随伴。 -/
theorem interpret_pull (A : CommAlgCat.{u} k) :
    modelPullback i A = pull (interpret i p q A) := by
  change _ = restriction Q (𝟙 A) q ⋙ modelPullback i A
  rw [restriction_id, Functor.id_comp]

end SHIGURE.Transport.Beck
