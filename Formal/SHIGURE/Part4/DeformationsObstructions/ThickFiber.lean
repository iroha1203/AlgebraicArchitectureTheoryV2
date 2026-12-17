import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReduces
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCorrection

/-! # All actual lifts of an edge with a fixed core -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  {A : Type v} [AddCommGroup A] [Module k A]
  {C : Type w} [AddCommGroup C] [Module k C] (ρ : A ≃ₗ[k] C)

/-- The actual maps over the larger ring lifting the prescribed operation. -/
abbrev Fiber (f : Operation ρ R) := {g : Operation ρ B // Reduces π ρ g f}

variable {ρ} {f : Operation ρ R} [Module.Free k C]

/-- Change an edge by the indicated translation at its target. -/
def move (g : Fiber π ρ f) (h : C ⊗[k] Kernel π) : Fiber π ρ f :=
  ⟨realize ρ B (insert π C h + g.val.val 0),by
    rw [reduces_iff,realize_zero,map_add,reduce_insert,zero_add]
    exact (reduces_iff π ρ _ _).mp g.property⟩

/-- The change acts by postcomposition with translation, on every original input. -/
theorem move_apply (g : Fiber π ρ f) (h : C ⊗[k] Kernel π) (x : B ⊗[k] A) :
    (move π g h).val.val x = insert π C h + g.val.val x := by
  change (realize ρ B _).val x = _
  rw [realize_apply,apply_eq ρ B g.val x,add_left_comm]

/-- The new constant term is the original one translated by the correction. -/
theorem move_zero (g : Fiber π ρ f) (h : C ⊗[k] Kernel π) :
    (move π g h).val.val 0 = insert π C h + g.val.val 0 := move_apply π g h 0

omit [Module.Free k C] in
/-- Equality at zero entails equality of the actual lifts. -/
theorem fiber_ext (g g' : Fiber π ρ f) (e : g.val.val 0 = g'.val.val 0) :
    g = g' := Subtype.ext ((translation ρ B).injective e)

end SHIGURE.AffineReduction
