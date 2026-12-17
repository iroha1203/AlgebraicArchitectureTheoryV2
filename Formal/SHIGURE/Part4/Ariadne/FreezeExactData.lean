import Mathlib.Algebra.Exact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Pullback of functionals with a fixed value module in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {A B C : Type*} (W : Type*)
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup W]
  [Module R A] [Module R B] [Module R C] [Module R W]

/-- The same precomposition applies to linear functionals over a field
and to integer-linear maps into the prescribed subgroup of ℚ/ℤ. -/
abbrev pull (f : A →ₗ[R] B) := LinearMap.lcomp R W f

/-- Surjectivity of the original map gives injectivity of the pullback. -/
theorem pull_injective (f : A →ₗ[R] B) (hf : Function.Surjective f) :
    Function.Injective (pull W f) := by
  intro u v h
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := hf b
  exact DFunLike.congr_fun h a

/-- A functional descends along a surjection exactly when it vanishes
on the kernel. -/
theorem descends (f : A →ₗ[R] B) (hf : Function.Surjective f) (u : A →ₗ[R] W) :
    u ∈ (pull W f).range ↔ f.ker ≤ u.ker := by
  constructor
  · rintro ⟨v,rfl⟩ a ha
    change v (f a) = 0
    rw [show f a = 0 from ha, map_zero]
  · intro h
    refine ⟨(f.ker.liftQ u h).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro a
    change f.ker.liftQ u h ((f.quotKerEquivOfSurjective hf).symm (f a)) = u a
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl

/-- Pulling a functional back to zero means that it kills the image. -/
theorem pull_zero (f : A →ₗ[R] B) (u : B →ₗ[R] W) :
    pull W f u = 0 ↔ f.range ≤ u.ker := by
  constructor
  · rintro h b ⟨a,rfl⟩
    exact DFunLike.congr_fun h a
  · exact fun h => LinearMap.ext fun a => h (show f a ∈ f.range from ⟨a,rfl⟩)

/-- Exactness in the middle of a dualized short exact sequence
requires no extension property of W. -/
theorem pull_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (pull W g) (pull W f) := by
  intro u
  exact (pull_zero W f u).trans (h.linearMap_ker_eq ▸ (descends W g hg u).symm)

end SHIGURE.Ariadne.Freeze
