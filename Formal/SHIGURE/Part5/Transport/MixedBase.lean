import Formal.SHIGURE.Part5.Transport.MixedComparison
import Mathlib.CategoryTheory.Products.Basic

/-!
# 命題14.6c　混合底圏上の随伴

## Implementation notes

単一出力の条件は理論の対象に課し、射には第7章の解釈の同値類をそのまま使う。
解釈そのものを射にすると、翻訳が導出可能な等式で一致する二つの解釈を区別してしまう。
右随伴は `modelPullback_eq` で商上に定義できる。構成14.6b の左随伴には翻訳式を
使うため、ここで代表を選び、右随伴の一致に沿って随伴を移す。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

/-- 命題14.6c の混合底圏。単一出力の理論の充満部分圏と可換係数代数の圏の積。 -/
abbrev Base (k : Type u) [CommRing k] :=
  ObjectProperty.FullSubcategory (SingleOutput (k := k)) ×
    CommAlgCat.{u} k

namespace Base

variable {k : Type u} [CommRing k] {X Y Z : Base k}

/-- 混合底圏の各対象で、第7章の Law を満たすモデル圏を使う。 -/
abbrev Fiber (X : Base k) := Models X.1.obj X.2

/-- 命題14.6c の解釈と係数射の対を、理論射の同値類を使って底圏の射にする。 -/
def arrow (X Y : Base k) (i : SemanticChanges.TensorTheory.Interpretation X.1.obj Y.1.obj)
    (b : X.2 ⟶ Y.2) : X ⟶ Y :=
  ⟨ObjectProperty.homMk i.arrow, b⟩

/-- `arrow` の合成は第7章の翻訳の合成と係数射の合成で計算できる。 -/
theorem arrow_comp (X Y Z : Base k)
    (i : SemanticChanges.TensorTheory.Interpretation X.1.obj Y.1.obj)
    (j : SemanticChanges.TensorTheory.Interpretation Y.1.obj Z.1.obj)
    (b : X.2 ⟶ Y.2) (c : Y.2 ⟶ Z.2) :
    arrow X Y i b ≫ arrow Y Z j c = arrow X Z (j.comp i) (b ≫ c) := rfl

/-- 構成14.6b の翻訳関係を与えるため、混合射の理論成分の代表を一つ取る。 -/
def representative (f : X ⟶ Y) :
    SemanticChanges.TensorTheory.Interpretation X.1.obj Y.1.obj :=
  Quotient.out f.1.hom

/-- `representative` と元の係数射から作った混合射は元の射に等しい。 -/
theorem arrow_representative (f : X ⟶ Y) :
    arrow X Y (representative f) f.2 = f := by
  apply CategoryTheory.Prod.hom_ext
  · exact ObjectProperty.hom_ext _ (Quotient.out_eq f.1.hom)
  · rfl

/-- 命題14.6c の右随伴。係数を制限してから第7章の理論射に沿って引き戻す。 -/
def pull (f : X ⟶ Y) : Fiber Y ⥤ Fiber X :=
  restriction Y.1.obj f.2 Y.1.property ⋙
    Quotient.liftOn f.1.hom (fun i => modelPullback i X.2)
      (fun i j h => modelPullback_eq i j h X.2)

/-- `pull` は任意の代表と係数射の対で命題14.6c の `right` に一致する。 -/
theorem pull_arrow (X Y : Base k)
    (i : SemanticChanges.TensorTheory.Interpretation X.1.obj Y.1.obj) (b : X.2 ⟶ Y.2) :
    pull (arrow X Y i b) = right i Y.1.property b := rfl

/-- `pull` の恒等則は係数制限と第7章の引き戻しの恒等則から従う。 -/
theorem pull_id (X : Base k) : pull (𝟙 X) = 𝟭 (Fiber X) := by
  change restriction X.1.obj (𝟙 X.2) X.1.property ⋙
    modelPullback (SemanticChanges.TensorTheory.Interpretation.identity X.1.obj) X.2 = _
  rw [restriction_id, Functor.id_comp, modelPullback_identity]

/-- 命題14.6c の右随伴の交換を使うと、`pull` は混合射の合成を反変に保つ。 -/
theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) : pull g ⋙ pull f = pull (f ≫ g) := by
  rw [← arrow_representative f, ← arrow_representative g, arrow_comp,
    pull_arrow, pull_arrow, pull_arrow]
  exact right_comp (representative f) (representative g) Y.1.property Z.1.property f.2 g.2

/-- 命題14.6c の左随伴。代表に構成14.6b を適用し、補題14.6a で係数を変える。 -/
def push (f : X ⟶ Y) : Fiber X ⥤ Fiber Y :=
  left (representative f) Y.1.property f.2

/-- 命題14.6c の混合底圏上の随伴。代表で計算した右随伴を `pull` に同定する。 -/
def adj (f : X ⟶ Y) : push f ⊣ pull f :=
  (mixed (representative f) Y.1.property f.2).ofNatIsoRight (eqToIso
    ((pull_arrow X Y (representative f) f.2).symm.trans (congrArg pull (arrow_representative f))))

end Base

end SHIGURE.Transport.Multilinear.Mixed
