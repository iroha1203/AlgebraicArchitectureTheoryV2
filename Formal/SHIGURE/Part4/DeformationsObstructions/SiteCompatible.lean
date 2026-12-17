import Formal.SHIGURE.Part4.DeformationsObstructions.SiteDifference
import Mathlib.CategoryTheory.Sites.Sheaf

/-! # Closed families and compatible sections in Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})

/-- The arrows of the chosen family with their actual domains. -/
abbrev arrows (U : I → Over W) : ∀ i, (U i).left ⟶ W := fun i => (U i).hom

/-- The equalities on all products are equivalent to the matching condition
on arrows out of any object of the site. -/
theorem matching (x : Entries (U := U) M) :
    delta N M 0 (encode N M x) = 0 ↔
      Presieve.Arrows.Compatible (M ⋙ forget Ab) (arrows U) x := by
  constructor
  · intro h i j Z a b e
    let X := Over.mk (a ≫ (U i).hom)
    let f : X ⟶ U i := Over.homMk a rfl
    let g : X ⟶ U j := Over.homMk b e.symm
    exact agree N M x h f g
  · intro h
    funext s
    rw [difference,Pi.zero_apply,sub_eq_zero]
    exact h (s 1) (s 0) (N.obj s).left (N.proj s 1).left (N.proj s 0).left
      ((Over.w (N.proj s 1)).trans (Over.w (N.proj s 0)).symm)

/-- Restrict a global section to the given domains. -/
def localize : M.obj (op W) →+ Entries (U := U) M where
  toFun x i := M.map (U i).hom.op x
  map_zero' := by ext i; exact map_zero (M.map _).hom
  map_add' x y := by ext i; exact map_add (M.map _).hom _ _

/-- A global section always gives a cocycle. -/
theorem local_closed (x : M.obj (op W)) :
    delta N M 0 (encode N M (localize M x)) = 0 :=
  (matching N M _).mpr (Presieve.Arrows.toCompatible (M ⋙ forget Ab) (arrows U) x).property

end SHIGURE.SiteCech
