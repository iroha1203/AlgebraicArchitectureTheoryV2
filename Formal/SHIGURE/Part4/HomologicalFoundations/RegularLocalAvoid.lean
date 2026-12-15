import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Choosing a parameter for the dimension induction in Lemma C.2

In a Noetherian local ring, prime avoidance applies to the finitely many
minimal primes together with the square of the maximal ideal.
-/

namespace SHIGURE.RationalPoint

open IsLocalRing

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- In the positive-dimensional step of Lemma C.2, choose a nonzero cotangent
class represented by an element outside every minimal prime. This step uses
only the Noetherian local hypotheses on the local ring at the point. -/
theorem exists_avoiding_parameter (hd : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  let m := maximalIdeal R
  have hheight : m.height ≠ 0 := by
    intro h
    apply hd.ne'
    rw [← maximalIdeal_height_eq_ringKrullDim, show (maximalIdeal R).height = 0 from h,
      WithBot.coe_zero]
  have hsquare : ¬ m ≤ m ^ 2 := by
    intro h
    rw [pow_two] at h
    have hm : m = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m
      (IsNoetherian.noetherian _) h (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    exact hheight (by rw [hm, Ideal.height_bot])
  have hfinite := (minimalPrimes.finite_of_isNoetherianRing R).insert (m ^ 2)
  have havoid : ¬ (m : Set R) ⊆ ⋃ p ∈ insert (m ^ 2) (minimalPrimes R), (p : Set R) := by
    intro h
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite hfinite (f := id)
      (m ^ 2) (m ^ 2) (fun _ hi hne _ ↦ ((Set.mem_insert_iff.mp hi).resolve_left hne).1.1)
      (I := m)).mp h
    change m ≤ p at hle
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact hsquare hle
    · haveI : p.IsPrime := hp.1.1
      apply hheight
      rw [hle.antisymm (le_maximalIdeal_of_isPrime p), Ideal.height_eq_primeHeight]
      exact Ideal.primeHeight_eq_zero_iff.mpr hp
  obtain ⟨x, hx, hnot⟩ := Set.not_subset.mp havoid
  refine ⟨x, hx, fun h ↦ hnot (Set.mem_iUnion₂.mpr ⟨m ^ 2, Set.mem_insert _ _, h⟩), ?_⟩
  exact fun p hp h ↦ hnot (Set.mem_iUnion₂.mpr ⟨p, Set.mem_insert_of_mem _ hp, h⟩)

end SHIGURE.RationalPoint
