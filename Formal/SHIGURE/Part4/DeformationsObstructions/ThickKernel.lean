import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData

/-! # The full vertex kernel over a free module -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  (A : Type v) [AddCommGroup A] [Module k A]

/-- Scalar extension preserves a surjective reduction. -/
theorem onto (hp : Function.Surjective π) : Function.Surjective (reduce π A) :=
  LinearMap.rTensor_surjective A (g := π.toLinearMap) hp

/-- Reduction in the two tensor orders agrees after applying the symmetry. -/
theorem swap_reduce (x : B ⊗[k] A) :
    π.toLinearMap.lTensor A (TensorProduct.comm k B A x) =
      TensorProduct.comm k R A (reduce π A x) := by
  induction x with
  | zero => simp
  | tmul => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

variable [Module.Free k A]

/-- Distinct corrections remain distinct as actual translations. -/
theorem faithful : Function.Injective (insert π A) := by
  have h := (LinearMap.ker π.toLinearMap).injective_subtype
  exact (TensorProduct.comm k A B).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := A) _ h)

/-- Every translation with trivial reduction comes from the coefficient module. -/
theorem exact_iff (x : B ⊗[k] A) : reduce π A x = 0 ↔ ∃ h, insert π A h = x := by
  have e := Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map π.toLinearMap)
  rw [← (TensorProduct.comm k R A).map_eq_zero_iff,← swap_reduce]
  refine (e _).trans ?_
  exact exists_congr fun h => (TensorProduct.comm k A B).toEquiv.apply_eq_iff_eq_symm_apply.symm

end SHIGURE.AffineReduction
