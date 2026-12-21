import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphCoherence
import Mathlib.Data.ZMod.Basic

/-! # Detecting a coefficient kernel on the graph generators (Theorem 22.2a)

## Implementation notes

The carrier is the free rank-one module over the source ring. The
universal property of the graph quotient detects equality of its
generators by a single map to the new coefficient ring. Specializing
modulo two then tests both a surviving and a vanishing generator. This
also distinguishes the changes of two originally injective comparisons.
-/

noncomputable section

namespace SHIGURE.Reconstruction.PresentedExtension

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Every generator on the line is a multiple of the class of one. -/
theorem scalar_point (x : R) :
    point R S R x = algebraMap R S x • point R S R 1 := by
  simpa only [smul_eq_mul, mul_one] using point_smul S x (1 : R)

/-- Exactly the kernel congruence of the coefficient map identifies the
generators of the presented line. -/
theorem scalar_point_eq_iff (x y : R) :
    point R S R x = point R S R y ↔ algebraMap R S x = algebraMap R S y := by
  constructor
  · intro h
    have e := congrArg (lift S (Algebra.linearMap R S)) h
    rw [lift_point, lift_point] at e
    exact e
  · intro h
    rw [scalar_point x, scalar_point y, h]

/-- The class of two dies on reduction modulo two and the class of one
remains distinct from the class of zero. -/
theorem binary_points :
    point ℤ (ZMod 2) ℤ 2 = point ℤ (ZMod 2) ℤ 0 ∧
      point ℤ (ZMod 2) ℤ 1 ≠ point ℤ (ZMod 2) ℤ 0 := by
  rw [scalar_point_eq_iff, Ne, scalar_point_eq_iff, map_zero, map_one, map_ofNat]
  exact ⟨by decide, one_ne_zero⟩

/-- Multiplication by two on the original integer carrier. -/
def double : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- The carrier injection is lost after changing coefficients, although
the identity on that same carrier stays injective. -/
theorem binary_comparisons :
    Function.Injective double ∧
      Function.Injective (map (ZMod 2) (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (map (ZMod 2) double) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    change 2 * x = 2 * y at h
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  · rw [map_id]
    exact Function.injective_id
  · intro h
    apply binary_points.2
    apply h
    rw [map_point, map_point, map_zero]
    have e : double 1 = 2 := by
      change (2 : ℤ) * 1 = 2
      rw [mul_one]
    rw [e]
    exact binary_points.1

end SHIGURE.Reconstruction.PresentedExtension
