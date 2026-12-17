import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData

/-! # Transport of vertex translations along the fixed edge core in Section 12.4

Both squares use only the algebra map on scalars and the linear equivalence
between the two vertex modules. They hold before choosing bases or lifts.
-/

namespace SHIGURE.AffineReduction
open TensorProduct

universe u v w
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  {A : Type v} [AddCommGroup A] [Module k A]
  {C : Type w} [AddCommGroup C] [Module k C] (ρ : A ≃ₗ[k] C)

/-- Section 12.4 API for `reduce`. The fixed edge isomorphism induces the same
transport on reduced translations as the core over the smaller ring. -/
theorem reduce_core (x : B ⊗[k] A) :
    reduce π C ((ρ.baseChange k B A C) x) = (ρ.baseChange k R A C) (reduce π A x) :=
  LinearMap.rTensor_baseChange π x ρ.toLinearMap

/-- Section 12.4 API for `insert`. The fixed edge isomorphism transports
corrections in the relative cell complex to the corresponding translations
over the larger ring, accounting for the exchange of tensor factors. -/
theorem insert_core (x : A ⊗[k] Kernel π) :
    insert π C ((ρ.rTensor (Kernel π)) x) = (ρ.baseChange k B A C) (insert π A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m => rw [LinearEquiv.rTensor_tmul, insert_pure, insert_pure, LinearEquiv.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end SHIGURE.AffineReduction
