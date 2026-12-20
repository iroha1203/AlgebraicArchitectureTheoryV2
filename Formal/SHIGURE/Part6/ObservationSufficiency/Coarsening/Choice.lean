import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Types.Basic

/-!
# 定理20.9　集合値候補の自然な切断と固定元

## Implementation notes

任意の groupoid の一つの同型類を充満部分圏とし、集合値関手の
`Functor.sections` を使う。対象ごとに同型を選ぶのは存在証明の中だけであり、
その値が同型によらないことを先に証明する。代表対象の自己同型だけが射である
一対象圏では、異なる対象間での自然性が明示されない。
-/

namespace SHIGURE.Coarsening

open CategoryTheory
universe v u w

variable {C : Type u} [Groupoid.{v} C] (X : C) (F : C ⥤ Type w)

/-- 定理20.9 で使う、X と同型なすべての対象からなる充満部分 groupoid の対象条件。 -/
abbrev component : ObjectProperty C := fun Y => Nonempty (X ⟶ Y)

/-- 定理20.9 の同型によらない輸送。自己同型の固定条件を二つの同型の差に適用する。 -/
theorem transport_independent (x : F.obj X) (hx : ∀ f : X ⟶ X, F.map f x = x)
    {Y : C} (a b : X ⟶ Y) : F.map a x = F.map b x := by
  calc
    F.map a x = F.map ((a ≫ inv b) ≫ b) x := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = F.map b x := by rw [FunctorToTypes.map_comp_apply, hx]

/-- 定理20.9 とその直後の集合値候補への一般化。すべての同型に関する自然性は、
代表対象でのすべての自己同型による固定元の存在と同値。 -/
theorem sections_iff_fixed :
    ((component X).ι ⋙ F).sections.Nonempty ↔
      ∃ x : F.obj X, ∀ a : X ⟶ X, F.map a x = x := by
  constructor
  · rintro ⟨s, hs⟩
    let x : (component X).FullSubcategory := ⟨X, ⟨𝟙 X⟩⟩
    refine ⟨s x, fun a => ?_⟩
    exact hs (ObjectProperty.homMk (X := x) (Y := x) a)
  · rintro ⟨x, hx⟩
    let a (Y : (component X).FullSubcategory) : X ⟶ Y.obj := Classical.choice Y.property
    refine ⟨fun Y => F.map (a Y) x, ?_⟩
    intro Y Z f
    change F.map f.hom (F.map (a Y) x) = F.map (a Z) x
    rw [← FunctorToTypes.map_comp_apply]
    exact transport_independent X F x hx _ _

end SHIGURE.Coarsening
