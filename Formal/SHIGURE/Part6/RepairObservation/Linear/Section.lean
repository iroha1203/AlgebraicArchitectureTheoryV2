import Formal.SHIGURE.Part6.RepairObservation.Linear.Output
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # A single linear choice of corrections on the whole image

Theorem 21.4, last step of the sufficiency proof.

## Implementation notes

The only choice of a linear inverse is made on the image of the
differential. A vector space is free by a choice of basis, hence
projective. This gives a section even in infinite dimension, without
requiring the differential to be onto the entire residual space.
Keeping the section as an argument also lets us compare different
choices in the same equation. Outside the image the required output
is the failure symbol. The finite solver of Proposition 21.9 computes
its own answers by elimination.
-/

namespace SHIGURE.Correction

section Field
variable {k H Y : Type*} [Field k] [AddCommGroup H] [Module k H]
  [AddCommGroup Y] [Module k Y] (D : H →ₗ[k] Y)

/-- Theorem 21.4. Split the map to its image before choosing a right
hand side, a known information fiber or a measurement. -/
noncomputable def imageSection : D.range →ₗ[k] H :=
  (D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict).choose

/-- The chosen section is a right inverse on the entire image. -/
theorem rangeRestrict_comp_imageSection :
    D.rangeRestrict.comp (imageSection D) = LinearMap.id :=
  (D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict).choose_spec

end Field

variable {R H Y : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup Y] [Module R Y] (D : H →ₗ[R] Y) (σ : D.range →ₗ[R] H)

/-- Equation (21.4) using one fixed section on all soluble right hand sides. -/
noncomputable def sectionOutput (y : Y) : Option H :=
  open scoped Classical in
  if h : y ∈ D.range then some (σ ⟨y, h⟩) else none

/-- Evaluation at any right hand side in the image, with no new
choice of a preimage. -/
theorem sectionOutput_of_mem {y : Y} (h : y ∈ D.range) :
    sectionOutput D σ y = some (σ ⟨y, h⟩) := by
  rw [sectionOutput, dif_pos h]

/-- Failure occurs exactly off the image, regardless of the choice on it. -/
theorem sectionOutput_eq_none_iff (y : Y) :
    sectionOutput D σ y = none ↔ y ∉ D.range := by
  by_cases h : y ∈ D.range
  · rw [sectionOutput_of_mem D σ h]
    simp [h]
  · rw [sectionOutput, dif_neg h]
    simp [h]

/-- A section supplies a genuine preimage in the correction module. -/
theorem apply_section (split : D.rangeRestrict.comp σ = LinearMap.id) (y : D.range) :
    D (σ y) = y.val :=
  congrArg Subtype.val (show D.rangeRestrict (σ y) = y from LinearMap.congr_fun split y)

variable {V : Type*} [AddCommGroup V] [Module R V] (E : Correction R V H Y)

/-- Theorem 21.4. Any linear splitting of this equation yields valid
fully evaluated outputs, including on insoluble inputs. -/
theorem valid_sectionOutput (σ : E.D.range →ₗ[R] H)
    (split : E.D.rangeRestrict.comp σ = LinearMap.id) (v : V) :
    E.Valid v (sectionOutput E.D σ (E.rhs v)) := by
  by_cases h : E.rhs v ∈ E.D.range
  · rw [sectionOutput_of_mem E.D σ h, E.valid_some]
    exact apply_section E.D σ split ⟨_, h⟩
  · rw [(sectionOutput_eq_none_iff E.D σ _).mpr h, E.valid_none_iff_notMem]
    exact h

end SHIGURE.Correction
