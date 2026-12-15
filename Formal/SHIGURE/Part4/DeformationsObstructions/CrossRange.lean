import Formal.SHIGURE.Part4.DeformationsObstructions.CrossTensor

/-!
# The image of the intersection in the coefficient sequence (Theorem 12.9)

Every tensor in (R/I) ⊗ J has a representative 1 ⊗ y with y in J.
The right unitor identifies its image in (R/I) ⊗ R with the class of y modulo I.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- For the two ideals of (12.4), the image of `toTensor` gives exactly the kernel
in the coefficient sequence used to compute the first Tor group. -/
theorem toTensor_range :
    LinearMap.range (toTensor I J) = LinearMap.ker (includeTensor I J) := by
  have hmem (y : J) :
      (1 : R ⧸ I) ⊗ₜ[R] y ∈ LinearMap.ker (includeTensor I J) ↔ (y : R) ∈ I := by
    change (1 : R ⧸ I) ⊗ₜ[R] (y : R) = 0 ↔ (y : R) ∈ I
    rw [← (TensorProduct.rid R (R ⧸ I)).map_eq_zero_iff, TensorProduct.rid_tmul,
      ← Algebra.algebraMap_eq_smul_one]
    exact Ideal.Quotient.eq_zero_iff_mem
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (hmem ⟨x.val, x.property.2⟩).mpr x.property.1
  · intro z hz
    obtain ⟨q, rfl⟩ := (TensorProduct.quotTensorEquivQuotSMul J I).symm.surjective z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk] at hz ⊢
    exact ⟨⟨y.val, (hmem y).mp hz, y.property⟩, rfl⟩

end SHIGURE.LawIntersection
