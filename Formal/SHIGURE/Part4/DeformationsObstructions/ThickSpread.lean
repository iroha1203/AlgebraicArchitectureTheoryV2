import Formal.SHIGURE.Part4.DeformationsObstructions.ThickOutside

/-! # Tensor products of relative cochains over finite cell sets (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
namespace Core
variable {k : Type u} [CommRing k] {I : Type w} (A : I → ModuleCat.{v} k) (U : Set I)

variable (N : Type t) [AddCommGroup N] [Module k N] [Finite I]

/-- First discard the fixed zero coordinates, then tensor the finite product
and extend by zero. No kernel commutation is needed for a non-flat N. -/
def relativeTensor : (vanishOn A U) ⊗[k] N ≃ₗ[k] vanishOn (withCoeffs A N) U :=
  ((outside A U).rTensor N).trans
    ((spread (fun i : ↥(Uᶜ) => A i.val) N).trans (outside (withCoeffs A N) U).symm)

/-- The component formula holds on every coordinate, including the fixed ones. -/
theorem relative_pure (x : vanishOn A U) (m : N) (i : I) :
    (relativeTensor A U N (x ⊗ₜ[k] m)).val i = x.val i ⊗ₜ[k] m := by
  by_cases hi : i ∈ U
  · rw [(relativeTensor A U N (x ⊗ₜ[k] m)).property i hi,x.property i hi,zero_tmul]
  · let j : ↥(Uᶜ) := ⟨i,hi⟩
    change outside (withCoeffs A N) U (relativeTensor A U N (x ⊗ₜ[k] m)) j = _
    rw [relativeTensor,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    rfl

end Core

end SHIGURE.AffineReduction
