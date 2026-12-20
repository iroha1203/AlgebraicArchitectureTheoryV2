import Formal.SHIGURE.Part6.RepairObservation.Linear.Section
import Formal.SHIGURE.Part6.RepairObservation.Effective.Scalar
import Mathlib.LinearAlgebra.Prod

/-! # Linear and unrestricted choices for the same equation

## Implementation notes

For the projection onto the first coordinate different lines through
the origin give different choices. Translating the line vertically
still gives valid corrections, but fails the zero test for linearity.
For the scalar equation of Proposition 21.9 there is no freedom in a
successful answer, and the section must recover the prescribed input.
-/

namespace SHIGURE.Correction.SectionExample

variable (k : Type*) [Field k]

/-- Theorem 21.4 with a redundant correction coordinate. -/
def projection : Correction k k (k × k) k :=
  ⟨LinearMap.fst k k k, LinearMap.id, 0⟩

local notation "E" => projection k

/-- The second coordinate never enters the equation of this example. -/
theorem projection_valid (v : k) (h : k × k) :
    (E).Valid v (some h) ↔ h.1 = v := by
  change h.1 = 0 + v ↔ _
  rw [zero_add]

/-- Two linear choices on the same image already disagree at one.
Uniqueness of factorization only applies after fixing the choice. -/
theorem distinct_sections :
    ∃ σ τ : (E).D.range →ₗ[k] k × k,
      (E).D.rangeRestrict.comp σ = LinearMap.id ∧
      (E).D.rangeRestrict.comp τ = LinearMap.id ∧
      sectionOutput (E).D σ 1 ≠ sectionOutput (E).D τ 1 := by
  let i := (E).D.range.subtype
  refine ⟨i.prod 0, i.prod i, rfl, rfl, ?_⟩
  have h : (1 : k) ∈ (E).D.range := ⟨(1, 0), rfl⟩
  rw [sectionOutput_of_mem _ _ h, sectionOutput_of_mem _ _ h]
  exact fun e => zero_ne_one (congrArg Prod.snd (Option.some.inj e))

/-- Correct numerical answers at every input need not be a linear
selection, even when those inputs are the right hand sides themselves. -/
theorem valid_non_linear :
    (∀ v : k, (E).Valid v (some (v, 1))) ∧
      ¬ ∃ f : k →ₗ[k] k × k, ∀ v : k, f v = (v, 1) := by
  refine ⟨fun v => (projection_valid k v _).mpr rfl, ?_⟩
  rintro ⟨f, hf⟩
  exact zero_ne_one (congrArg Prod.snd ((map_zero f).symm.trans (hf 0)))

/-- Equation (21.4) distinguishes the zero correction from failure
for a zero differential and a varying right hand side. -/
theorem zero_differential :
    let D : k →ₗ[k] k := 0
    sectionOutput D (imageSection D) 0 = some 0 ∧
      sectionOutput D (imageSection D) 1 = none := by
  intro D
  constructor
  · rw [sectionOutput_of_mem D _ D.range.zero_mem]
    exact congrArg some (map_zero (imageSection D))
  · rw [sectionOutput_eq_none_iff]
    exact fun ⟨_, h⟩ => zero_ne_one h

open Effective

/-- In Proposition 21.9 the section of the scalar correction matrix
returns exactly the input. This answer distinguishes zero and one. -/
theorem scalar_output (v : Fin 1 → k) :
    let A := (Scalar.data k).E
    sectionOutput A.D (imageSection A.D) (A.rhs v) = some v := by
  intro A
  have mem := (A.solvable_iff_mem v).mp (Scalar.solvable k v)
  have h := A.valid_sectionOutput _ (rangeRestrict_comp_imageSection A.D) v
  rw [sectionOutput_of_mem A.D _ mem] at h ⊢
  exact congrArg some ((Scalar.equation k v _).mp h)

end SHIGURE.Correction.SectionExample
