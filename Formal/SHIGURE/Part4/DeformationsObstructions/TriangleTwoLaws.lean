import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRepresentatives
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSquares

/-! # The conormal classes for the two choices of residual (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite

/-- Idempotence kills every conormal section on every open. -/
theorem e_trivial (X : (Opens Point)ᵒᵖ) (z : (normal e).obj X) : z = 0 := by
  obtain ⟨x,rfl⟩ := send_onto e X z
  rw [send_zero,idempotent]
  exact x.property

/-- For the nilpotent residual every ideal section survives faithfully. -/
def etaNormal (A : Opens Point) :
    ((law eta).generated J).atObj (op A) ≃+ (normal eta).obj (op A) :=
  AddEquiv.ofBijective (send eta (op A)) ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    rw [send_zero,nil,Ideal.mem_bot] at h
    exact Subtype.ext h, send_onto eta _⟩

end SHIGURE.Triangle
