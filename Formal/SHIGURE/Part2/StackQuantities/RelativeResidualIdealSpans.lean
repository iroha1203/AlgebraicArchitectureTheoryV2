import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeometry

/-! # The coefficient span of an original residual source

The tensor source map has the span of its original unit images as range.
This is the module form of the ideal image calculation, without flatness.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualGeometry
open scoped TensorProduct
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  (S : Type u) [CommRing S] [Algebra R S] [Algebra S B]

/-- The range of the scalar-extended ideal inclusion, transported through
the algebra comparison, is the coefficient span of the original ideal unit images. -/
theorem comparedResidualInclusion_range_eq_span (I : Ideal A) (e : S ⊗[R] A ≃ₐ[S] B) :
    (comparedResidualInclusion S I e).range =
      Submodule.span S (Set.range (fun x : I => e (1 ⊗ₜ[R] (x : A)))) := by
  change (e.toLinearMap.comp ((I.restrictScalars R).subtype.baseChange S)).range = _
  rw [LinearMap.range_comp]
  change ((I.restrictScalars R).baseChange S).map e.toLinearMap = _
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨(y : A), y.property, rfl⟩, rfl⟩

/-- An actual scalar-extension algebra comparison turns ideal image into
ordinary coefficient-module span, retaining the original ideal as source. -/
theorem idealMap_restrictScalars_eq_span (I : Ideal A) (e : S ⊗[R] A ≃ₐ[S] B)
    (f : A →+* B)
    (unit : e.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom = f) :
    (I.map f).restrictScalars S = Submodule.span S (f '' (I : Set A)) := by
  have he : ((SHIGURE.baseChangeIdeal (R := R) S I).map e.toRingHom).restrictScalars S =
      (I.map f).restrictScalars S := by
    have hI : (I.map
        (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom).map e.toRingHom =
        I.map f := by
      rw [Ideal.map_map, unit]
    exact congrArg (fun J : Ideal B => J.restrictScalars S) hI
  rw [← he, ← comparedResidualInclusion_range S I e, comparedResidualInclusion_range_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y : A), y.property, (congrArg (fun g : A →+* B => g y) unit).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, congrArg (fun g : A →+* B => g y) unit⟩

end SHIGURE.StackQuantities.ResidualGeometry
