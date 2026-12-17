import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Reduction of a vertex module in Section 12.4

## Implementation notes

The text writes A ⊗ T. We use its canonical symmetry T ⊗ A for the
actual operations, so that base change supplies a T-linear core on the
nose. The correction module keeps the order A ⊗ M of the relative
complex. Writing insert with the symmetry, instead of postulating an
abstract identification of kernels, makes the change of order explicit
even on individual translations.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  (A : Type v) [AddCommGroup A] [Module k A]

/-- The coefficient module of the extension, with its original scalar restriction. -/
abbrev Kernel := ↥(LinearMap.ker π.toLinearMap)

/-- The linear kernel and the underlying ideal have exactly the same elements. -/
theorem mem_kernel (b : B) : b ∈ LinearMap.ker π.toLinearMap ↔ b ∈ RingHom.ker π := Iff.rfl

/-- Reduction in the scalar-first order used by base change of linear equivalences. -/
def reduce : B ⊗[k] A →ₗ[k] R ⊗[k] A := π.toLinearMap.rTensor A

/-- Reduction on a pure tensor. -/
theorem reduce_pure (b : B) (x : A) : reduce π A (b ⊗ₜ[k] x) = π b ⊗ₜ[k] x := rfl

/-- Map the vertex coefficients to translations. For a free vertex
module this map is injective by `faithful` in ThickKernel. -/
def insert : A ⊗[k] Kernel π →ₗ[k] B ⊗[k] A :=
  (TensorProduct.comm k A B).toLinearMap.comp ((LinearMap.ker π.toLinearMap).subtype.lTensor A)

/-- An elementary correction acts by its original coefficient in the larger ring. -/
theorem insert_pure (x : A) (m : Kernel π) : insert π A (x ⊗ₜ[k] m) = m.val ⊗ₜ[k] x := rfl

end SHIGURE.AffineReduction
