import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Regular

/-! # Removing a generator in a quotient (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

/-- Under a surjective map killing one of the displayed generators the
remaining generators suffice for the maximal ideal of the target. -/
theorem erase_generator (f : R →+* S) (hf : Function.Surjective f)
    {s : Finset R} (hs : Ideal.span (s : Set R) = maximalIdeal R)
    {x : R} (hx : x ∈ s) (h : f x = 0) :
    ∃ t : Finset S, t.card + 1 ≤ s.card ∧ Ideal.span (t : Set S) = maximalIdeal S := by
  classical
  have hm : (maximalIdeal R).map f = maximalIdeal S := by
    have he := IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective f hf (K := maximalIdeal S))
    rw [← he, Ideal.map_comap_of_surjective f hf]
  refine ⟨(s.erase x).image f, ?_, ?_⟩
  · exact (Nat.add_le_add_right Finset.card_image_le 1).trans_eq
      (Finset.card_erase_add_one hx)
  · have he : (s : Set R) = insert x (↑(s.erase x) : Set R) := by
      rw [← Finset.coe_insert, Finset.insert_erase hx]
    rw [← hs, he, Ideal.map_span, Set.image_insert_eq, h, Ideal.span_insert_zero] at hm
    rwa [Finset.coe_image]

end SHIGURE.RationalPoint
