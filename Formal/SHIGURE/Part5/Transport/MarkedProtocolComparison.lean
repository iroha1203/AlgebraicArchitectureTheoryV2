import Formal.SHIGURE.Part5.Transport.MarkedProtocolRestriction

/-!
# 構成14.10b　生の一段階の全比較

## Implementation notes

固定観測上の二つの同型の間に、状態写像の可換式と印の保存式を課す。
比較対象には許容条件を課さない。逆の比較の条件は前向きの式から導く。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
namespace Step

/-- 両端の同型で状態写像と印を保つもの。 -/
structure Comparison (x y : Step O P) where
  /-- 始域の比較。 -/
  left : x.src ≅ y.src
  /-- 終域の比較。 -/
  right : x.dst ≅ y.dst
  /-- 状態写像の可換性。 -/
  square (a) : x.h a ≫ right.hom.left.app a = left.hom.left.app a ≫ y.h a
  /-- 始域の印の保存。 -/
  points (a) : P.map (left.hom.left.app a) (x.mark a) = y.mark a

namespace Comparison

variable {x y z : Step O P}

/-- 両端の比較による外延性。 -/
@[ext] theorem ext {f g : Comparison x y}
    (l : f.left = g.left) (r : f.right = g.right) : f = g := by
  cases f
  cases g
  congr

/-- 生記録の恒等比較。 -/
def refl (x : Step O P) : Comparison x x where
  left := Iso.refl _
  right := Iso.refl _
  square _ := (Category.comp_id _).trans (Category.id_comp _).symm
  points _ := congrFun (P.map_id _) _

/-- 印の保存は始域比較の合成で閉じる。 -/
def trans (f : Comparison x y) (g : Comparison y z) : Comparison x z where
  left := f.left ≪≫ g.left
  right := f.right ≪≫ g.right
  square a := by
    change x.h a ≫ f.right.hom.left.app a ≫ g.right.hom.left.app a =
      (f.left.hom.left.app a ≫ g.left.hom.left.app a) ≫ z.h a
    rw [← Category.assoc,f.square,Category.assoc,g.square,Category.assoc]
  points a := by
    change P.map (f.left.hom.left.app a ≫ g.left.hom.left.app a) _ = _
    rw [P.map_comp]
    exact (congrArg (P.map (g.left.hom.left.app a)) (f.points a)).trans (g.points a)

/-- 各頂点での同型。 -/
def atVertex {A B : Over O} (f : A ≅ B) (a : Paths V) : A.left.obj a ≅ B.left.obj a :=
  ((Over.forget O).mapIso f).app a

/-- 比較を逆にしても可換式と印が保たれる。 -/
def symm (f : Comparison x y) : Comparison y x where
  left := f.left.symm
  right := f.right.symm
  square a := by
    apply (cancel_epi (atVertex f.left a).hom).mp
    change (atVertex f.left a).hom ≫ y.h a ≫ (atVertex f.right a).inv =
      (atVertex f.left a).hom ≫ (atVertex f.left a).inv ≫ x.h a
    have h : x.h a ≫ (atVertex f.right a).hom = (atVertex f.left a).hom ≫ y.h a := f.square a
    rw [Iso.hom_inv_id_assoc,← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  points a := by
    rw [← f.points]
    exact congrFun (P.mapIso (atVertex f.left a)).hom_inv_id _

end Comparison

/-- 比較を全て使う生記録の亜群。 -/
instance groupoid : Groupoid (Step O P) where
  Hom := Comparison
  id := Comparison.refl
  comp := Comparison.trans
  inv := Comparison.symm
  id_comp _ := Comparison.ext (Iso.refl_trans _) (Iso.refl_trans _)
  comp_id _ := Comparison.ext (Iso.trans_refl _) (Iso.trans_refl _)
  assoc _ _ _ := Comparison.ext (Iso.trans_assoc _ _ _) (Iso.trans_assoc _ _ _)
  inv_comp _ := Comparison.ext (Iso.symm_self_id _) (Iso.symm_self_id _)
  comp_inv _ := Comparison.ext (Iso.self_symm_id _) (Iso.self_symm_id _)

end Step
end SHIGURE.Transport.Execution.Marked
