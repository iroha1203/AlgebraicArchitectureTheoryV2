import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeometry

/-! # Tensor images of an arbitrary residual source

A residual map can have a larger source than its image ideal. Factoring the
original map surjectively through that ideal and tensoring the factor proves
that its full source has the expected image after every coefficient change.
No flatness or injectivity is required.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualGeometry

open scoped TensorProduct

universe u

variable {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- The original residual map, with its codomain restricted to its actual
image ideal. The source is unchanged. -/
def fullSourceIdealFactor (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) : M →ₗ[R] I :=
  φ.codRestrict (I.restrictScalars R) (fun x => image ▸ φ.mem_range_self x)

/-- The ideal factor has exactly the original ambient value. -/
theorem fullSourceIdealFactor_apply (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) (x : M) :
    (fullSourceIdealFactor φ I image x : A) = φ x := rfl

/-- Every element of the image ideal has an original source preimage. -/
theorem fullSourceIdealFactor_surjective (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) :
    Function.Surjective (fullSourceIdealFactor φ I image) := by
  intro x
  have hx : (x : A) ∈ φ.range := image.symm ▸ x.property
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Subtype.ext hy⟩

/-- The original map factors through the actual ideal inclusion. -/
theorem fullSourceIdealFactor_inclusion (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) :
    (I.subtype.restrictScalars R).comp (fullSourceIdealFactor φ I image) = φ := rfl

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Right exactness preserves the surjective ideal factor for arbitrary
coefficient extensions. -/
theorem tensorFullSourceIdealFactor_surjective (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) :
    Function.Surjective ((fullSourceIdealFactor φ I image).baseChange S) :=
  LinearMap.lTensor_surjective S (fullSourceIdealFactor_surjective φ I image)

/-- The scalar extension of the full original source map factors through
the scalar extension of its original ideal inclusion. -/
theorem tensorFullSource_factorization (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) :
    φ.baseChange S = (tensorResidualInclusion S I).comp
      ((fullSourceIdealFactor φ I image).baseChange S) := by
  change φ.baseChange S = ((I.subtype.restrictScalars R).baseChange S).comp
    ((fullSourceIdealFactor φ I image).baseChange S)
  rw [← LinearMap.baseChange_comp]
  rfl

/-- The image of the full tensor source is the extended original ideal,
even when tensoring the original source map creates a kernel. -/
theorem tensorFullSource_range (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) :
    (φ.baseChange S).range =
      (SHIGURE.baseChangeIdeal (R := R) S I).restrictScalars S := by
  rw [tensorFullSource_factorization S φ I image, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (tensorFullSourceIdealFactor_surjective S φ I image),
    Submodule.map_top]
  exact tensorResidualInclusion_range S I

variable {B : Type u} [CommRing B] [Algebra S B]

/-- An actual ambient algebra comparison transports the image while
retaining the full tensor source of the original residual map. -/
theorem comparedFullSource_range (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) (e : S ⊗[R] A ≃ₐ[S] B) :
    (e.toLinearMap.comp (φ.baseChange S)).range =
      ((SHIGURE.baseChangeIdeal (R := R) S I).map e.toRingHom).restrictScalars S := by
  rw [tensorFullSource_factorization S φ I image, ← LinearMap.comp_assoc,
    LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (tensorFullSourceIdealFactor_surjective S φ I image),
    Submodule.map_top]
  exact comparedResidualInclusion_range S I e

/-- If the ambient comparison has the given unit map, the compared full
source has exactly the ordinary image of the original ideal under that map. -/
theorem comparedFullSource_range_idealMap (φ : M →ₗ[R] A) (I : Ideal A)
    (image : φ.range = I.restrictScalars R) (e : S ⊗[R] A ≃ₐ[S] B)
    (f : A →+* B)
    (unit : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom = f) :
    (e.toLinearMap.comp (φ.baseChange S)).range = (I.map f).restrictScalars S := by
  rw [comparedFullSource_range S φ I image e]
  change ((I.map
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom).map
      e.toRingHom).restrictScalars S = _
  rw [Ideal.map_map, unit]

/-- On pure tensors the compared full source map is the actual ambient
comparison applied to the original residual value. -/
theorem comparedFullSource_tmul (φ : M →ₗ[R] A) (e : S ⊗[R] A ≃ₐ[S] B)
    (s : S) (x : M) :
    (e.toLinearMap.comp (φ.baseChange S)) (s ⊗ₜ[R] x) = e (s ⊗ₜ[R] φ x) := rfl

end SHIGURE.StackQuantities.ResidualGeometry
