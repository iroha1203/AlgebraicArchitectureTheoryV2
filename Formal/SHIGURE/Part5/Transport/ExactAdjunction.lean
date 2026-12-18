import Formal.SHIGURE.Part5.Transport.ExactTransport

/-!
# 構成14.4　座標を変えた随伴同値

## Implementation notes

順方向と逆方向の座標を両方とも選び直す。自然同型を単位と余単位に適用した
結果を全体圏に送り、各対象における座標の順逆を打ち消す。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Exact

namespace FiberLift

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {a b : B} {e : a ≅ b}
  (F H : FiberLift p e) (G L : FiberLift p e.symm)

/-- 座標変更で単位を移すと新しい座標での単位になる。 -/
theorem unit_compare (X : p.Fiber a) :
    (F.equivalence G).unit.app X ≫ (G.compareIso L).hom.app (F.functor.obj X) ≫
      L.functor.map ((F.compareIso H).hom.app X) =
      (H.equivalence L).unit.app X := by
  apply Subtype.ext
  change ((F.iso X).hom ≫ (G.iso (F.obj X)).hom) ≫
    ((G.iso (F.obj X)).inv ≫ (L.iso (F.obj X)).hom) ≫
    (L.iso (F.obj X)).inv ≫ ((F.iso X).inv ≫ (H.iso X).hom) ≫ (L.iso (H.obj X)).hom =
      (H.iso X).hom ≫ (L.iso (H.obj X)).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- 座標の比較に続けて新しい余単位を取ると元の余単位に戻る。 -/
theorem counit_compare (Y : p.Fiber b) :
    (F.compareIso H).hom.app (G.functor.obj Y) ≫
      H.functor.map ((G.compareIso L).hom.app Y) ≫
        (H.equivalence L).counit.app Y = (F.equivalence G).counit.app Y := by
  apply Subtype.ext
  change ((F.iso (G.obj Y)).inv ≫ (H.iso (G.obj Y)).hom) ≫
    ((H.iso (G.obj Y)).inv ≫ ((G.iso Y).inv ≫ (L.iso Y).hom) ≫ (H.iso (L.obj Y)).hom) ≫
    (H.iso (L.obj Y)).inv ≫ (L.iso Y).inv = (F.iso (G.obj Y)).inv ≫ (G.iso Y).inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end FiberLift

namespace Native

variable {I : Type u} {K : I → Type u} {a b : Base K} (e : a ≅ b)

/-- 標準再添字づけの後の各 sort で選ぶ同じ種類の担体と座標の同型。 -/
abbrev Coordinates :=
  ∀ X : (Total.projection K (native I)).Fiber a,
    Σ Y : b.lang.P.signature.SortType → Type u,
      ∀ s, (canonical X.val (atBase e X)).obj.model.obj.carrier s ≃ Y s

/-- 各対象での座標の選び直しを射の共役に使う。 -/
def chosenLifts (t : Coordinates e) : FiberLift (Total.projection K (native I)) e :=
  lifts e fun X => coordinates X.val (atBase e X) (t X).1 (t X).2

/-- 構成14.4 の二つの順方向の関手の自然同型。 -/
def coordinateIso (t : Coordinates e) :
    (transport e).functor ≅ (chosenLifts e t).functor :=
  (standardLifts e).compareIso (chosenLifts e t)

/-- 定理14.5 で順逆両方の座標を指定した随伴同値。 -/
def coordinateEquivalence (t : Coordinates e) (u : Coordinates e.symm) :
    (Total.projection K (native I)).Fiber a ≌ (Total.projection K (native I)).Fiber b :=
  (chosenLifts e t).equivalence (chosenLifts e.symm u)

end Native
end SHIGURE.Transport.Exact
