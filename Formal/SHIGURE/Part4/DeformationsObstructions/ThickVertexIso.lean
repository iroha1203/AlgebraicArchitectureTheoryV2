import Formal.SHIGURE.Part4.DeformationsObstructions.ThickVertex

/-! # Comparison coefficients at a free vertex in Section 12.4

## Implementation notes

Composing evaluation at zero with the inverse of `kernelIso` keeps the
coefficient order of the relative complex. A basis expansion would introduce
a choice of coordinates into the reconstruction of the actual comparison.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  (A : Type v) [AddCommGroup A] [Module k A] [Module.Free k A]

/-- Classification of all single-vertex comparisons in Section 12.4.
Freeness identifies the reduction kernel with the degree-zero coefficients. -/
def vertexIso : Vertex π A ≃ (A ⊗[k] Kernel π) :=
  (vertexKernel π A).trans (kernelIso π A).symm.toEquiv

/-- Realization by `vertexIso` acts by the translation used for conjugating edges. -/
theorem vertex_symm_apply (b : A ⊗[k] Kernel π) (x : B ⊗[k] A) :
    ((vertexIso π A).symm b).val x = insert π A b + x := rfl

/-- The coefficient extracted by `vertexIso` recovers the original Section 12.4
comparison on every input of the extended module. -/
theorem vertex_apply (e : Vertex π A) (x : B ⊗[k] A) :
    e.val x = insert π A (vertexIso π A e) + x := by
  rw [← vertex_symm_apply, Equiv.symm_apply_apply]

end SHIGURE.AffineReduction
