import Formal.SHIGURE.Part5.Transport.ExactFiber
import Formal.SHIGURE.Part4.Ariadne.StrongLiftBijective

/-!
# 系14.5a　同一の底にある実現の図式

## Implementation notes

辺と経路の可換式を持つ図式を添字圏からの関手として表す。有限個の生成辺を
持っていてもループの反復から無限個の射ができるので、射全体の有限性は課さない。
比較射では、添字圏が空でも底射を取り出せるように底射と各成分を併記する。
-/

open CategoryTheory CategoryTheory.Functor
universe u v w z i j
noncomputable section
namespace SHIGURE.Transport.Exact

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]

/-- 共通の底とそのファイバーにおける図式。 -/
structure Diagram (p : E ⥤ B) (J : Type i) [Category.{j} J] where
  /-- 記録で共通の底。 -/
  base : B
  /-- 図式の各頂点、各辺と経路の関係。 -/
  data : J ⥤ p.Fiber base

namespace Diagram
variable {p : E ⥤ B} {J : Type i} [Category.{j} J]

/-- 底を変える射の自然性を記述するために全体圏へ送る。 -/
abbrev raw (X : Diagram p J) : J ⥤ E := X.data ⋙ Functor.Fiber.fiberInclusion

/-- 全成分で同じ底射を用いる図式の比較。 -/
structure Hom (X Y : Diagram p J) where
  /-- 全成分に共通の底射。 -/
  base : X.base ⟶ Y.base
  /-- 全ての辺と可換な構造保存射。 -/
  map : X.raw ⟶ Y.raw
  /-- 各成分が指定された底射の上にある。 -/
  over (k : J) : p.IsHomLift base (map.app k)

variable {X Y Z : Diagram p J}

/-- 底と全成分が等しい比較射を同定する。 -/
@[ext] theorem Hom.ext {f g : Hom X Y} (b : f.base = g.base) (m : f.map = g.map) :
    f = g := by cases f; cases g; congr

/-- 図式の恒等比較。 -/
def identity (X : Diagram p J) : Hom X X where
  base := 𝟙 _
  map := 𝟙 _
  over k := (𝟙 (X.data.obj k) : X.data.obj k ⟶ X.data.obj k).property

/-- 図式を比較する射の成分ごとの合成。 -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  map := f.map ≫ g.map
  over k := by
    letI := f.over k
    letI := g.over k
    exact IsHomLift.comp p f.base g.base (f.map.app k) (g.map.app k)

/-- 同じ仕様の図式全体の圏。 -/
instance : Category (Diagram p J) where
  Hom := Hom
  id := identity
  comp := comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- 記録の共通の底を取り出す。 -/
def projection (p : E ⥤ B) (J : Type i) [Category.{j} J] : Diagram p J ⥤ B where
  obj X := X.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 実現の図式と比較を取り出す。 -/
def forget (p : E ⥤ B) (J : Type i) [Category.{j} J] : Diagram p J ⥤ J ⥤ E where
  obj X := X.raw
  map f := f.map
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 指定した位置の実現を取り出す。 -/
def vertex (p : E ⥤ B) (k : J) : Diagram p J ⥤ E where
  obj X := X.raw.obj k
  map f := f.map.app k
  map_id _ := rfl
  map_comp _ _ := rfl

variable {b : B} {e : X.base ≅ b} (F : FiberLift p e)

/-- 全頂点と辺へ同じ関手を適用した図式。 -/
def move (X : Diagram p J) {e : X.base ≅ b} (F : FiberLift p e) : Diagram p J :=
  ⟨b, X.data ⋙ F.functor⟩

/-- 各頂点の標準射からできる図式の標準同型。 -/
def standard (X : Diagram p J) {e : X.base ≅ b} (F : FiberLift p e) : X ≅ X.move F where
  hom := ⟨e.hom, whiskerLeft X.data F.inclusionIso.hom, fun k => F.over (X.data.obj k)⟩
  inv := ⟨e.inv, whiskerLeft X.data F.inclusionIso.inv, fun k => F.over_inv (X.data.obj k)⟩
  hom_inv_id := by
    refine Hom.ext e.hom_inv_id ?_
    exact NatTrans.ext (funext fun k => (F.iso (X.data.obj k)).hom_inv_id)
  inv_hom_id := by
    refine Hom.ext e.inv_hom_id ?_
    exact NatTrans.ext (funext fun k => (F.iso (X.data.obj k)).inv_hom_id)

/-- 図式全体でも任意の後続射に対して前合成は全単射となる。 -/
theorem bijective (Z : Diagram p J) (v : b ⟶ Z.base) :
    Function.Bijective (Ariadne.precompLift (projection p J) (X.standard F).hom (Z := Z) v) :=
  (Ariadne.strong_iff (projection p J) (X.standard F).hom).mp (Ariadne.Strong.iso _ (X.standard F)) Z v

end Diagram
end SHIGURE.Transport.Exact
