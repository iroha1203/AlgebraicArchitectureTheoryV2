import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCorrection
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-! # Vertex comparisons over a reduction in Section 12.4

## Implementation notes

An actual comparison is an affine automorphism with identity linear part
which reduces to the identity on every input. Starting with a translation
vector would assume that these exhaust the comparisons. Evaluation at zero
proves this first in the ambient module, before using freeness to identify
the kernel with the coefficients of the relative complex.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  (A : Type v) [AddCommGroup A] [Module k A]

/-- The two conditions on a single vertex comparison in Section 12.4,
before imposing the equations along edges. -/
abbrev Vertex :=
  {e : (B ⊗[k] A) ≃ᵃ[B] (B ⊗[k] A) //
    e.linear = LinearEquiv.refl B _ ∧ ∀ x, reduce π A (e x) = reduce π A x}

/-- Evaluation at zero recovers the translation of a Section 12.4 comparison.
The identity core suffices to reconstruct the map from this value. -/
def vertexKernel : Vertex π A ≃ LinearMap.ker (reduce π A) where
  toFun e := ⟨e.val 0, LinearMap.mem_ker.mpr ((e.property.2 0).trans (map_zero _))⟩
  invFun b := ⟨AffineEquiv.constVAdd B (B ⊗[k] A) b.val, rfl, fun x => by
    change reduce π A (b.val + x) = reduce π A x
    rw [map_add, LinearMap.mem_ker.mp b.property, zero_add]⟩
  left_inv e := by
    refine Subtype.ext (AffineEquiv.ext fun x => ?_)
    change e.val 0 + x = e.val x
    have h := e.val.map_vadd 0 x
    rw [e.property.1] at h
    change e.val (x + 0) = x + e.val 0 at h
    rw [add_zero, add_comm x] at h
    exact h.symm
  right_inv b := Subtype.ext (add_zero b.val)

end SHIGURE.AffineReduction
