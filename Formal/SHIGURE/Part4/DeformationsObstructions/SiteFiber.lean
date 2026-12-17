import Formal.SHIGURE.Part4.DeformationsObstructions.SiteKernel
import Mathlib.Algebra.AddTorsor.Defs

/-! # The full fiber of global sections in Theorem 12.13 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}}
variable {ι : M ⟶ E} {π : E ⟶ Q} {s : Q.obj (op W)}
namespace Kernel
variable (k : Kernel ι π)
include k

/-- The actual lifts of a section over W. -/
abbrev Fiber (π : E ⟶ Q) (s : Q.obj (op W)) :=
  {z : E.obj (op W) // π.app (op W) z = s}

/-- Translate a global lift by the image of a coefficient section. -/
def shift (a : M.obj (op W)) (x : Fiber π s) : Fiber π s :=
  ⟨x.val + ι.app (op W) a,by
    rw [map_add,x.property,(k.exact W _).mpr ⟨a,rfl⟩,add_zero]⟩

/-- The difference of two lifts lies in the image of a coefficient section. -/
theorem in_image (x y : Fiber π s) : ∃ a, ι.app (op W) a = x.val - y.val := by
  rw [← k.exact,map_sub,x.property,y.property,sub_self]

/-- Recover the coefficient that sends the second lift to the first. -/
def distance (x y : Fiber π s) : M.obj (op W) := (k.in_image x y).choose

/-- The recovered translation has the required image. -/
theorem distance_apply (x y : Fiber π s) :
    ι.app (op W) (k.distance x y) = x.val - y.val :=
  (k.in_image x y).choose_spec

/-- Translating by the difference reaches the specified lift. -/
theorem shift_distance (x y : Fiber π s) : k.shift (k.distance x y) y = x := by
  apply Subtype.ext
  change y.val + ι.app _ (k.distance x y) = x.val
  rw [distance_apply,add_comm,sub_add_cancel]

/-- No two translations send a given lift to the same lift. -/
theorem distance_shift (a : M.obj (op W)) (x : Fiber π s) :
    k.distance (k.shift a x) x = a := by
  apply k.mono W
  rw [distance_apply]
  exact add_sub_cancel_left _ _

end Kernel

end SHIGURE.SiteCech
