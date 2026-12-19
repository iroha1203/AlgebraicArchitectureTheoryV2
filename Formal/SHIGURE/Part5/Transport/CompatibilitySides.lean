import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Whiskering

/-!
# 構成14.10c　固定部分の両側と同定を同じ添字圏に入れる

## Implementation notes

固定部分 K の各頂点を二つに複製する。同じ頂点の両側を結ぶ恒等経路が同定とその逆を表す。
-/

open CategoryTheory
universe v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {K : Type v} [Category.{w} K] {A : Type*} [Category A]
/-- 同じ部分圏の二つの写しとそれらの間の同定を含む圏。 -/
abbrev Sides (K : Type v) [Category.{w} K] :=
  InducedCategory K (Prod.fst : K × Bool → K)

/-- 固定部分の一方を選ぶ関手。 -/
def side (b : Bool) : K ⥤ Sides K where
  obj k := (k,b)
  map f := ⟨f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 二つの写しを結ぶ同型。 -/
def bridge (k : K) : (side false).obj k ≅ (side true).obj k :=
  InducedCategory.isoMk (Iso.refl k)

/-- 図式から固定部分の同定を読む。 -/
def across (F : Sides K ⥤ A) : side false ⋙ F ≅ side true ⋙ F :=
  NatIso.ofComponents (fun k => F.mapIso (bridge k)) (by
    intro i j f
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    apply congrArg F.map
    apply InducedCategory.hom_ext
    change f ≫ 𝟙 j = 𝟙 i ≫ f
    rw [Category.id_comp, Category.comp_id])

/-- どの関手を後から施しても、同定はその関手による像になる。 -/
theorem across_map {B : Type*} [Category B] (F : Sides K ⥤ A) (G : A ⥤ B) :
    across (F ⋙ G) = CategoryTheory.Functor.isoWhiskerRight (across F) G := rfl

end SHIGURE.Transport.Constraint.Compatibility.Supported
