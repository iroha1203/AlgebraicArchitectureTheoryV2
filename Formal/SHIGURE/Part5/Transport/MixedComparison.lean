import Formal.SHIGURE.Part5.Transport.MixedSquare
import Formal.SHIGURE.Part5.Transport.MixedCanonical
import Formal.SHIGURE.Part5.Transport.ScalarUnit
import Formal.SHIGURE.Part5.Transport.TreeUnit

/-!
# 命題14.6c　解釈と係数の左随伴の比較

## Implementation notes

解釈の合成とスカラー制限との交換は右随伴側で厳密な関手の一致になる。
第7章の等式と補題14.6a、構成14.6b の随伴から標準比較を作る。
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

/-- 解釈を二度適用する左随伴の比較。 -/
def composite (A : CommAlgCat.{u} k) :
    Relative.left i q A ⋙ Relative.left j w A ≅ Relative.left (j.comp i) w A :=
  canonical ((Relative.adjunction i q A).comp (Relative.adjunction j w A))
    (Relative.adjunction (j.comp i) w A) (modelPullback_comp i j A)

/-- 解釈の恒等射に対する比較。 -/
def identity (P : SemanticChanges.TensorTheory.Presentation k) (p : SingleOutput P)
    (A : CommAlgCat.{u} k) :
    Relative.left (SemanticChanges.TensorTheory.Interpretation.identity P) p A ≅ 𝟭 _ :=
  canonical (Relative.adjunction _ p A) Adjunction.id (modelPullback_identity P A)

/-- 命題14.6c の解釈と係数変更を入れ替える自然同型。 -/
def delta : Relative.left i q A ⋙ coefficientChange Q b ≅
    coefficientChange P b ⋙ Relative.left i q B :=
  canonical ((Relative.adjunction i q A).comp (adjunction Q q b))
    ((adjunction P p b).comp (Relative.adjunction i q B)) (square i p q b).symm

/-- 混合射に沿う左随伴。 -/
def left := Relative.left i q A ⋙ coefficientChange Q b

/-- 混合射に沿う右随伴。 -/
def right := restriction Q b q ⋙ modelPullback i A

/-- 混合した変更もモデル圏の随伴を与える。 -/
def mixed : left i q b ⊣ right i q b :=
  (Relative.adjunction i q A).comp (adjunction Q q b)

/-- 混合した右随伴の合成。 -/
theorem right_comp (c : B ⟶ C) :
    right j w c ⋙ right i q b = right (j.comp i) w (b ≫ c) := by
  change restriction W c w ⋙ ((modelPullback j B ⋙ restriction Q b q) ⋙ modelPullback i A) = _
  rw [square j q w b]
  change restriction W (b ≫ c) w ⋙ (modelPullback j A ⋙ modelPullback i A) = _
  rw [modelPullback_comp]
  rfl

/-- 混合射を二度適用する左随伴の標準同型。 -/
def compose (c : B ⟶ C) :
    left i q b ⋙ left j w c ≅ left (j.comp i) w (b ≫ c) :=
  canonical ((mixed i q b).comp (mixed j w c)) (mixed (j.comp i) w (b ≫ c))
    (right_comp i j q w b c)

/-- 混合随伴は解釈の随伴とスカラー拡張の随伴の合成に等しい。 -/
theorem mixed_eq : mixed i q b =
    (Relative.adjunction i q A).comp (adjunction Q q b) := rfl

/-- 二つの混合射をまとめる比較は、右随伴の合成に付随する標準比較。 -/
theorem compose_eq_canonical (c : B ⟶ C) : compose i j q w b c =
    canonical ((mixed i q b).comp (mixed j w c)) (mixed (j.comp i) w (b ≫ c))
      (right_comp i j q w b c) := rfl

end SHIGURE.Transport.Multilinear.Mixed
