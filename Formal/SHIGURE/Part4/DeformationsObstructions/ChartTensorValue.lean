import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData

/-! # Reading a relation value in the scalar-first tensor order -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)


/-- Passing from the relation ideal to the square-zero kernel and then
including gives the same result as direct polynomial evaluation. -/
theorem insert_value (A : Type v) [AddCommGroup A] [Module k A]
    {N C : Type u} [AddCommGroup N] [Module k N] [AddCommGroup C] [Module k C]
    (m : N →ₗ[k] Kernel π) (j : N →ₗ[k] C) (g : C →ₗ[k] B)
    (e : ∀ z, (m z).val = g (j z)) (x : A ⊗[k] N) :
    insert π A (m.lTensor A x) =
      g.rTensor A (j.rTensor A (TensorProduct.comm k A N x)) := by
  induction x with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a n =>
    rw [LinearMap.lTensor_tmul,insert_pure,e,TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul,LinearMap.rTensor_tmul]

end SHIGURE.AffineReduction
