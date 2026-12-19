import Formal.SHIGURE.Part5.Transport.MatePure
import Formal.SHIGURE.Part5.Transport.MateRepresent

/-!
# 設定15.1　補題14.6a と構成14.6b からの生成比較

## Implementation notes

両側の随伴を係数変更、上下の随伴を解釈に取る。解釈と係数変更の交換は命題14.6c の delta であり、混合底圏の正方形の表示に戻せる。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Beck
open Multilinear Multilinear.Mixed Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  {A B : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (p : SingleOutput P) (q : SingleOutput Q) (b : A ⟶ B)

/-- 係数制限と等式理論の左随伴の間の比較。 -/
def deltaMap :
    restriction P b p ⋙ Relative.left i q A ⟶ Relative.left i q B ⋙ restriction Q b q :=
  generated (adjunction P p b) (adjunction Q q b) (delta i p q b)

/-- 構成14.6b の左随伴を混合底圏の順方向と同定する。 -/
def interpretIso (A : CommAlgCat.{u} k) :
    Relative.left i q A ≅ push (interpret i p q A) :=
  canonical (Relative.adjunction i q A) (adj _) (interpret_pull i p q A)

/-- 正方形の各辺を混合底の表示に戻すときの生成比較の可換式。 -/
theorem delta_mixed :
    (eqToHom (scalar_pull p b) ◫ (interpretIso i p q A).hom) ≫
        mixedMap (scalar p b) (interpret i p q A) (interpret i p q B) (scalar q b)
          (commute i p q b) =
      deltaMap i p q b ≫ ((interpretIso i p q B).hom ◫ eqToHom (scalar_pull q b)) :=
  mixed_change _ _ _ _ (commute i p q b)
    (adjunction P p b) (Relative.adjunction i q A) (Relative.adjunction i q B) (adjunction Q q b)
    (scalar_pull p b) (interpret_pull i p q A) (interpret_pull i p q B) (scalar_pull q b)
    (square i p q b).symm

end SHIGURE.Transport.Beck
