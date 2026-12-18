import Formal.SHIGURE.Part5.Transport.RecordLift
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# 命題14.6　実現・変更・観測の射影との交換

## Implementation notes

頂点の任意の関手による観測には、標準射を観測した同型の合成を使う。
辺は射圏への関手で読み、その比較は両端の比較で構成する。
辺の可換性には共役した二段の輸送と直接の輸送の間の自然性を用いる。
-/

open CategoryTheory
universe u v w z i j r l m
noncomputable section
namespace SHIGURE.Transport.Exact.Record

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {J : Type i} [Category.{j} J] (W : Diagram p J ⥤ Type r)
  {C : Type l} [Category.{m} C] {k k' : J}

/-- 指定した位置の実現から値・事実などの観測を取り出す。 -/
def observe (k : J) (R : E ⥤ C) : W.Elements ⥤ C :=
  CategoryOfElements.π W ⋙ Diagram.vertex p k ⋙ R

/-- 任意の辺を取り出す。比較射の成分はその辺を含む可換正方形になる。 -/
def change (h : k ⟶ k') : W.Elements ⥤ Arrow E where
  obj X := Arrow.mk (X.fst.raw.map h)
  map f := Arrow.homMk (f.val.map.app k) (f.val.map.app k') (f.val.map.naturality h).symm
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

variable {W} (X : W.Elements) {b c : B} {d : X.fst.base ≅ b} {f : b ≅ c}
  (F : FiberLift p d) (G : FiberLift p f) (H : FiberLift p (d ≪≫ f))

/-- 指定した位置の観測値の比較は、各標準射で値を運んだ同型から得られる。 -/
theorem observe_comparison (k : J) (R : E ⥤ C) :
    (observe W k R).map (((lift W F).comparison (lift W G) (lift W H)).hom.app (atBase X)).val =
      (R.mapIso (G.iso (F.obj (X.fst.data.obj k)))).inv ≫
        (R.mapIso (F.iso (X.fst.data.obj k))).inv ≫
        (R.mapIso (H.iso (X.fst.data.obj k))).hom := by
  refine (congrArg R.map ((vertex_comparison X F G H k).trans
    (F.comparison_val G H _))).trans ?_
  rw [R.map_comp, R.map_comp]
  rfl

/-- 恒等比較は観測された標準射の逆。 -/
theorem observe_identity (I : FiberLift p (Iso.refl X.fst.base)) (k : J) (R : E ⥤ C) :
    (observe W k R).map ((lift W I).identityComparison.hom.app (atBase X)).val =
      (R.mapIso (I.iso (X.fst.data.obj k))).inv := by
  exact (congrArg R.map (vertex_identity X I k)).trans (congrArg R.map (I.identityComparison_val _))

/-- 合成比較を各辺に射影した正方形の両端は実現の合成比較になる。 -/
theorem change_comparison (h : k ⟶ k') :
    let u := (change W h).map (((lift W F).comparison (lift W G) (lift W H)).hom.app (atBase X)).val
    u.left = ((F.comparison G H).hom.app (X.fst.data.obj k)).val ∧
    u.right = ((F.comparison G H).hom.app (X.fst.data.obj k')).val :=
  ⟨vertex_comparison X F G H k,vertex_comparison X F G H k'⟩

/-- 恒等比較を射影した正方形も両端の実現の恒等比較を使う。 -/
theorem change_identity (I : FiberLift p (Iso.refl X.fst.base)) (h : k ⟶ k') :
    let u := (change W h).map ((lift W I).identityComparison.hom.app (atBase X)).val
    u.left = (I.identityComparison.hom.app (X.fst.data.obj k)).val ∧
    u.right = (I.identityComparison.hom.app (X.fst.data.obj k')).val :=
  ⟨vertex_identity X I k,vertex_identity X I k'⟩

end SHIGURE.Transport.Exact.Record
