import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLocal

/-! # Comparison of local lifts in Theorem 12.13 -/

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

variable (x y : Choices U π s)
include k

/-- Two choices differ by a unique family of coefficient sections. -/
theorem adjustment : ∃! a, push ι a = y.val - x.val := by
  apply k.entries
  rw [map_sub,y.property,x.property,sub_self]

/-- The two cochains of differences differ by the displayed coboundary. -/
theorem change (a : Entries (U := U) M) (ha : push ι a = y.val - x.val) :
    k.gap N y - k.gap N x = delta N M 0 (encode N M a) := by
  apply k.injective N 1
  rw [map_sub,k.image,k.image,← delta_act,← encode_push,ha,map_sub,map_sub]

/-- The class is independent of the family of lifts. -/
theorem independent :
    classOf N M 1 (k.cocycle N y) = classOf N M 1 (k.cocycle N x) := by
  obtain ⟨a,ha,_⟩ := k.adjustment x y
  rw [← sub_eq_zero,← map_sub,classOf_zero N M (n := 0)]
  exact ⟨encode N M a,(k.change N x y a ha).symm⟩

end Kernel

end SHIGURE.SiteCech
