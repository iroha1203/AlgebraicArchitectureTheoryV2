import Formal.SHIGURE.Part6.LocalVisibilityGluing.RowCriterion

/-! # The even image and tests of elimination

The integral case of Example 20.20 and finite checks of Theorem 20.19.

## Implementation notes

The inverse on the even integers is the factor constructed by the first
isomorphism theorem. Requiring its values on every integer would impose
the additional linear extension condition tested below. We also test
elimination with coincident rows, a missing direction, and zero columns.
-/

namespace SHIGURE.LocalVisibility.Examples

open Matrix Smith

/-- The public reading in the integer instance of Example 20.20. -/
def twice : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2

/-- Equality of the two kernels in Example 20.20, each the zero submodule. -/
theorem integer_kernels :
    LinearMap.ker twice = ⊥ ∧ LinearMap.ker (LinearMap.id : ℤ →ₗ[ℤ] ℤ) = ⊥ := by
  constructor
  · apply LinearMap.ker_eq_bot.mpr
    intro a b hab
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab
  · exact LinearMap.ker_eq_bot.mpr fun _ _ h => h

/-- The actual public image is precisely the subgroup of even integers. -/
theorem mem_twice_range (x : ℤ) : x ∈ LinearMap.range twice ↔ 2 ∣ x :=
  ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

/-- Theorem 20.19 gives a linear map defined on exactly that image. -/
noncomputable def half : LinearMap.range twice →ₗ[ℤ] ℤ :=
  linearFactor twice LinearMap.id (integer_kernels.1.le.trans integer_kernels.2.ge)

/-- The image decoder of Example 20.20 returns the original integer. -/
theorem half_twice (t : ℤ) : half ⟨2 * t, t, rfl⟩ = t :=
  linearFactor_apply twice LinearMap.id _ t

/-- Example 20.20. The full integer output is locally visible. -/
theorem integer_visible : Visible (fun t : ℤ => 2 * t) id :=
  ⟨fun y => half ⟨y.val, y.property⟩, funext fun t => (half_twice t).symm⟩

/-- Extending the image decoder would force the stated impossible
equation at the generator of the ambient free module. -/
theorem forced_double (g : ℤ →ₗ[ℤ] ℤ)
    (hg : ∀ y : LinearMap.range twice, g y.val = half y) : 2 * g 1 = 1 := by
  calc
    2 * g 1 = g (2 * 1) := (map_smul g (2 : ℤ) (1 : ℤ)).symm
    _ = half ⟨2 * 1, 1, rfl⟩ := hg ⟨2 * 1, 1, rfl⟩
    _ = 1 := half_twice 1

/-- Example 20.20. No linear extension to the surrounding integer line exists. -/
theorem half_no_extension :
    ¬ ∃ g : ℤ →ₗ[ℤ] ℤ, ∀ y : LinearMap.range twice, g y.val = half y := by
  rintro ⟨g, hg⟩
  have := forced_double g hg
  omega

section Elimination

universe u
variable (K : Type u) [Field K] [DecidableEq K]

/-- Equal rows give a successful test even if the matrix has a kernel. -/
theorem same_rows {m n} (B : Mat K m n) :
    kernelViolation (fieldStrategy K) B B = none :=
  (gaussian_none_iff_row_le B B).mpr le_rfl

/-- When the public matrix misses the identity direction, elimination
returns a concrete invisible nonzero parameter. -/
theorem missing_direction :
    ∃ t : Fin 1 → K, kernelViolation (fieldStrategy K) (0 : Mat K 1 1) (1 : Mat K 1 1) = some t ∧ t ≠ 0 := by
  cases h : kernelViolation (fieldStrategy K) (0 : Mat K 1 1) (1 : Mat K 1 1) with
  | none =>
    have he := (kernelViolation_none_iff _ _ _).mp h (fun _ => 1) (Matrix.zero_mulVec _)
    rw [Matrix.one_mulVec] at he
    exact False.elim (one_ne_zero (α := K) (congrFun he 0))
  | some t =>
    have ht := (kernelViolation_some _ _ _ h).2
    rw [Matrix.one_mulVec] at ht
    exact ⟨t, rfl, ht⟩

/-- The zero-dimensional parameter case is covered by the same procedure. -/
theorem no_columns {m p} (B : Mat K m 0) (L : Mat K p 0) :
    kernelViolation (fieldStrategy K) B L = none := by
  apply (kernelViolation_none_iff _ _ _).mpr
  intro t _
  rw [Subsingleton.elim t 0, Matrix.mulVec_zero]

end Elimination
end SHIGURE.LocalVisibility.Examples
