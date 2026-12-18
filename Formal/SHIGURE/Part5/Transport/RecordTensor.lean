import Formal.SHIGURE.Part5.Transport.RecordScalars
import Formal.SHIGURE.Part5.Transport.RecordComparison
import Formal.SHIGURE.Part5.Transport.ModeFixedTensor

/-!
# 命題14.6　実現の比較を宣言制限と係数変更へ渡す

## Implementation notes

係数加群を固定した指定付き実現の射から実際のテンソルモデル射を使う。
全体圏の射の終域にある引き戻しを残すと、底の等式の書き換えを必要としない。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest

variable {k : Type u} [CommRing k] {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, Equations k (r.obj a).lang.P.signature)
  (d : PresentationData r L) (R : CommAlgCat.{u} k) (N : I → ModuleCat.{u} R)
  {a b c : J} {e : a ≅ b} {z : b ≅ c}

/-- 固定係数の射から、第7章の解釈で終域を引き戻したテンソルモデルの射を読む。 -/
abbrev linearPart {A B : (row r L d R).Fixed (coefficients r L d R) N} (m : A ⟶ B) :=
  m.val.arrow.map.fiber.hom

/-- 任意の座標の標準比較を取り出してから、指定宣言で二段の係数変更と比較する。 -/
theorem compare_scalars
    (F : FiberLift ((row r L d R).fixedProjection (coefficients r L d R) N) e)
    (G : FiberLift ((row r L d R).fixedProjection (coefficients r L d R) N) z)
    (H : FiberLift ((row r L d R).fixedProjection (coefficients r L d R) N) (e ≪≫ z))
    (X : ((row r L d R).fixedProjection (coefficients r L d R) N).Fiber a)
    (U : SemanticChanges.TensorTheory.Context
      (L (G.obj (F.obj X)).val.val.data.obj.base).presentation)
    {S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    let m := linearPart r L d R N ((F.comparison G H).hom.app X).val
    let n := (modelPullback U.inclusion R).map m
    ((coefficientChange U.selected f ⋙ coefficientChange U.selected g).map n) ≫
        (modelScalarTower U.selected f g).hom.app _ =
      (modelScalarTower U.selected f g).hom.app _ ≫
        (coefficientChange U.selected (f ≫ g)).map n :=
  Record.retained_natural f g U _

end SHIGURE.Transport.Exact.TensorTest
