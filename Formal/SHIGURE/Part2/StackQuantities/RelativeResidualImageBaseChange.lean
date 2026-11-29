import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualTensorRange

/-! # Image ideals from full Cartesian source comparisons

The source comparison is a scalar-extension equivalence of the original
module. Unit tensors retain the given inclusion square. The existing
full-source tensor range theorem then transports image ideals without flatness.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGeometry
open scoped TensorProduct
universe u
variable {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S]
  {B N : Type u} [CommRing B] [Algebra S B] [AddCommGroup N] [Module S N]

/-- Unit compatibility determines the whole scalar-extended inclusion
through linearity, before any concrete sheaf sections are substituted. -/
theorem comparedFullSource_eq_from_unit (φ : M →ₗ[R] A) (ψ : N →ₗ[S] B)
    (source : S ⊗[R] M ≃ₗ[S] N) (ambient : S ⊗[R] A ≃ₐ[S] B)
    (unit : ∀ x, ambient (1 ⊗ₜ[R] φ x) = ψ (source (1 ⊗ₜ[R] x))) :
    ambient.toLinearMap.comp (φ.baseChange S) = ψ.comp source.toLinearMap := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s x =>
    have hs : s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change ambient.toLinearMap ((φ.baseChange S) (s ⊗ₜ[R] x)) = ψ (source (s ⊗ₜ[R] x))
    rewrite [hs]
    simp only [LinearMap.map_smul, LinearEquiv.map_smul]
    exact congrArg (s • ·) (unit x)
  | add t v ht hv => simp only [map_add, ht, hv]

/-- Actual source and ambient scalar-extension comparisons carry the
original image ideal to the new image, including nonflat coefficient changes. -/
theorem fullSource_imageIdeal_baseChange (φ : M →ₗ[R] A) (ψ : N →ₗ[S] B)
    (I : Ideal A) (J : Ideal B)
    (image : φ.range = I.restrictScalars R) (image' : ψ.range = J.restrictScalars S)
    (source : S ⊗[R] M ≃ₗ[S] N) (ambient : S ⊗[R] A ≃ₐ[S] B)
    (f : A →+* B)
    (ambientUnit : ambient.toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom = f)
    (inclusionUnit : ∀ x, ambient (1 ⊗ₜ[R] φ x) = ψ (source (1 ⊗ₜ[R] x))) :
    I.map f = J := by
  have compare := comparedFullSource_eq_from_unit S φ ψ source ambient inclusionUnit
  have h : (I.map f).restrictScalars S = J.restrictScalars S := by
    rewrite [← comparedFullSource_range_idealMap S φ I image ambient f ambientUnit,
      compare, LinearMap.range_comp, LinearMap.range_eq_top.mpr source.surjective,
      Submodule.map_top, image']
    rfl
  apply Ideal.ext
  intro x
  exact SetLike.ext_iff.mp h x

end SHIGURE.StackQuantities.ResidualGeometry
