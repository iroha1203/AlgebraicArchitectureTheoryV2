import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorModel
import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow

/-!
# The intersection quotient and the coefficient sequence (Theorem 12.9)

Implementation notes. Resolve R/I in the first variable throughout.
Use the coefficient sequence of J so the connecting morphism lands
in (R/I) ⊗ J. The class of x in (I ∩ J)/(IJ) corresponds to 1 ⊗ x.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory MonoidalCategory DerivedTensor
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- The submodule IJ in the intersection in (12.4). -/
abbrev productInside : Submodule R ↥(I ⊓ J) :=
  Submodule.comap (I ⊓ J).subtype (I * J)

/-- The third quotient in formula (12.4). -/
abbrev excess := ↥(I ⊓ J) ⧸ productInside I J

/-- Assign the pure tensor 1 ⊗ x to an intersection element. -/
def toTensor : ↥(I ⊓ J) →ₗ[R] (R ⧸ I) ⊗[R] J :=
  (TensorProduct.mk R (R ⧸ I) J 1).comp (Submodule.inclusion inf_le_right)

/-- The tensor of the inclusion J → R with R/I. -/
def includeTensor : (R ⧸ I) ⊗[R] J →ₗ[R] (R ⧸ I) ⊗[R] R :=
  J.subtype.lTensor (R ⧸ I)

/-- The kernel defining the intersection quotient is exactly IJ. -/
theorem toTensor_ker : LinearMap.ker (toTensor I J) = productInside I J := by
  ext x
  let y : J := ⟨x.val, x.property.2⟩
  change (1 : R ⧸ I) ⊗ₜ[R] y = 0 ↔ (y : R) ∈ I * J
  rw [← TensorProduct.quotTensorEquivQuotSMul_symm_mk I y,
    EmbeddingLike.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_top_iff, Ideal.smul_eq_mul]

/-- The short exact sequence used to compute Tor in (12.4). -/
def idealSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom J.subtype) (ModuleCat.ofHom J.mkQ)
    (ModuleCat.hom_ext (by ext x; exact Submodule.Quotient.mk_eq_zero _ |>.mpr x.property))

/-- Inclusion of the ideal and the quotient map are short exact. -/
theorem idealSequence_exact : (idealSequence J).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (by
    intro y
    change J.mkQ y = 0 ↔ y ∈ Set.range J.subtype
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩)
  mono_f := (ModuleCat.mono_iff_injective _).mpr J.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr J.mkQ_surjective

end SHIGURE.LawIntersection
