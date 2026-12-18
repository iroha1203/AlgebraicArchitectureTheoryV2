import Formal.SHIGURE.Part6.PartialPresentations.RestrictionTests

/-! # Separate answers from the finite tests of Theorem 18.18

## Implementation notes

On a free integer line the identity restriction has many values with
one lift each. A zero restriction has just one value with many lifts.
Over a field the identity equation has a unique solution but this
does not make an arbitrary requested value attainable.
-/

namespace SHIGURE.Observation.Repair
open Smith Matrix

/-- The integral computation distinguishes a singleton image from a unique lift. -/
theorem invisible_integer :
    let t := integerTests (0 : Mat ℤ 1 1) 0 (0 : Mat ℤ 1 1) 0
    t.1 = true ∧ t.2.1 = true ∧ t.2.2.1 ≠ true ∧ t.2.2.2 ≠ true := by
  rw [integerTests_eq]
  obtain ⟨hi, hr, hl, hg⟩ :=
    tests_spec (0 : Mat ℤ 1 1) 0 (0 : Mat ℤ 1 1) 0 integerStrategy
  have h (p : Fin 1 → ℤ) : p ∈ lifts (0 : Mat ℤ 1 1) 0 (0 : Mat ℤ 1 1) 0 :=
    ⟨zero_mulVec _, zero_mulVec _⟩
  refine ⟨hi.mpr ((singleton_image_iff _ _ _).mpr
    ⟨⟨0, zero_mulVec _⟩, fun _ _ => zero_mulVec _⟩),
    hr.mpr ((mem_range_iff _ _ _ _).mpr ⟨0, h 0⟩), ?_, ?_⟩
  · exact fun ht => (zero_ne_one : (0 : ℤ) ≠ 1)
      (congrFun ((hl.mp ht).unique (h 0) (h 1)) 0)
  · exact fun ht => (zero_ne_one : (0 : ℤ) ≠ 1)
      (congrFun ((hg.mp ht).unique (h 0).1 (h 1).1) 0)

/-- The identity restriction retains the previously invisible direction. -/
theorem visible_integer :
    let t := integerTests (0 : Mat ℤ 1 1) 0 (1 : Mat ℤ 1 1) 0
    t.1 ≠ true ∧ t.2.2.1 = true := by
  rw [integerTests_eq]
  obtain ⟨hi, _, hl, _⟩ :=
    tests_spec (0 : Mat ℤ 1 1) 0 (1 : Mat ℤ 1 1) 0 integerStrategy
  constructor
  · intro ht
    have h := ((singleton_image_iff _ _ _).mp (hi.mp ht)).2 1 (zero_mulVec _)
    rw [one_mulVec] at h
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrFun h 0)
  · exact hl.mpr ⟨0, ⟨zero_mulVec _, mulVec_zero _⟩,
      fun _ h => (one_mulVec _).symm.trans h.2⟩

/-- Unique global repair over a field does not lift the wrong local value. -/
theorem wrong_target (K : Type*) [Field K] [DecidableEq K] :
    let t := fieldTests (1 : Mat K 1 1) 0 (1 : Mat K 1 1) 1
    t.2.2.2 = true ∧ t.2.1 ≠ true := by
  rw [fieldTests_eq]
  obtain ⟨_, hr, _, hg⟩ :=
    tests_spec (1 : Mat K 1 1) 0 (1 : Mat K 1 1) 1 (fieldStrategy K)
  refine ⟨hg.mpr ⟨0, mulVec_zero _, fun _ h => (one_mulVec _).symm.trans h⟩, ?_⟩
  intro ht
  obtain ⟨p, hp, he⟩ := (mem_range_iff _ _ _ _).mp (hr.mp ht)
  exact (zero_ne_one : (0 : K) ≠ 1) (congrFun (hp.symm.trans he) 0)

end SHIGURE.Observation.Repair
