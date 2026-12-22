import Formal.SHIGURE.Part2.MinimalRing.IntegerWordExample
import Formal.SHIGURE.Part2.MinimalRing.ReverseRanges
import Mathlib.RingTheory.Ideal.Span

/-! # The image of the integer dual observation in §23.4

## Implementation notes

Use the system from Part 2 with identity input and no operation names.
Evaluation at one identifies the dual of the integer line with the line.
The product in the length-zero observation and the direct sum in the
all-word observation have different types. Compare both images in the
same dual module before taking their integer coordinates.
-/

namespace SHIGURE.MinimalRing.IntegerExample

open SHIGURE.Minimal

/-- A functional factors through multiplication by two precisely when its
value at one is even. The quotient supplies an actual preimage. -/
theorem mem_twice_dualMap_range (f : Module.Dual ℤ ℤ) :
    f ∈ LinearMap.range twice.dualMap ↔ (2 : ℤ) ∣ f 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g 1, ?_⟩
    change g ((2 : ℤ) • (1 : ℤ)) = 2 * g 1
    rw [map_smul, smul_eq_mul]
  · rintro ⟨k, hk⟩
    refine ⟨k • LinearMap.id, ?_⟩
    apply (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).injective
    change k • ((2 : ℤ) • (1 : ℤ)) = f 1
    rw [smul_eq_mul, smul_eq_mul, mul_one, hk, mul_comm]

/-- Dualizing the identification of the single output factor leaves the
image of the actual bounded observation unchanged. -/
theorem boundedObservation_dualMap_range :
    LinearMap.range (boundedObservationMap system observation () 0).dualMap =
      LinearMap.range twice.dualMap := by
  rw [← boundedObservation_comp_equiv, ← LinearMap.dualMap_comp_dualMap]
  exact (LinearMap.range_comp_of_range_eq_top _ observationProductEquiv.dualMap.range).symm

/-- At bound zero the functional of value two occurs, but the identity
functional does not, even though the underlying observation is injective. -/
theorem boundedObservation_range_test :
    twice ∈ LinearMap.range (boundedObservationMap system observation () 0).dualMap ∧
      (LinearMap.id : Module.Dual ℤ ℤ) ∉
        LinearMap.range (boundedObservationMap system observation () 0).dualMap := by
  rw [boundedObservation_dualMap_range, mem_twice_dualMap_range, mem_twice_dualMap_range]
  exact ⟨⟨1, rfl⟩, show ¬ (2 : ℤ) ∣ 1 by decide⟩

/-- The only output word is the empty word, so finite sums of all-word
observations give exactly the range of the dual of multiplication by two. -/
theorem allWordDualObservation_range :
    LinearMap.range (allWordDualObservationMap system observation ()) =
      LinearMap.range twice.dualMap := by
  have values : allObservationValues system observation () =
      (LinearMap.range twice.dualMap : Set (Module.Dual ℤ ℤ)) := by
    ext f
    constructor
    · rintro ⟨t, w, g, rfl⟩
      cases w with
      | nil => exact ⟨g, rfl⟩
      | snoc w e => exact nomatch e
    · rintro ⟨g, rfl⟩
      exact ⟨(), Word.nil (), g, rfl⟩
  rw [range_allWordDualObservationMap, values, Submodule.span_eq]

/-- Under evaluation at one the image of the dual map is the ideal `2ℤ`. -/
theorem twice_dualMap_image :
    (LinearMap.range twice.dualMap).map (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toLinearMap =
      Ideal.span {(2 : ℤ)} := by
  ext n
  rw [Submodule.mem_map_equiv, mem_twice_dualMap_range, Ideal.mem_span_singleton]
  let e := LinearMap.ringLmapEquivSelf ℤ ℤ ℤ
  change (2 : ℤ) ∣ e (e.symm n) ↔ (2 : ℤ) ∣ n
  rw [e.apply_symm_apply]

/-- The counterexample after Lemma 23.8. The bounded dual observation and
the all-word dual observation both have image exactly `2ℤ` in this coordinate. -/
theorem integer_dualObservation_image :
    (LinearMap.range (boundedObservationMap system observation () 0).dualMap).map
        (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toLinearMap = Ideal.span {(2 : ℤ)} ∧
      (LinearMap.range (allWordDualObservationMap system observation ())).map
        (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toLinearMap = Ideal.span {(2 : ℤ)} := by
  rw [boundedObservation_dualMap_range, allWordDualObservation_range]
  exact ⟨twice_dualMap_image, twice_dualMap_image⟩

end SHIGURE.MinimalRing.IntegerExample
