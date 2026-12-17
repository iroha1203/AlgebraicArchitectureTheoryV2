import Formal.SHIGURE.Part4.DeformationsObstructions.SiteSpecified

/-! # Locally liftable sections form a subgroup in Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}}

namespace Kernel
variable (U) (π : E ⟶ Q)

/-- The domain of the connecting homomorphism for this particular cover. -/
def liftable : AddSubgroup (Q.obj (op W)) where
  carrier := {s | Nonempty (Choices U π s)}
  zero_mem' := ⟨0,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro s t ⟨x⟩ ⟨y⟩
    exact ⟨x.val + y.val,by rw [map_add,x.property,y.property,map_add]⟩
  neg_mem' := by
    rintro s ⟨x⟩
    exact ⟨-x.val,by rw [map_neg,x.property,map_neg]⟩

/-- Read membership as the existence of actual sections on the given cover. -/
theorem mem_liftable (s : Q.obj (op W)) :
    s ∈ liftable U π ↔ Nonempty (Choices U π s) := Iff.rfl

end Kernel

end SHIGURE.SiteCech
