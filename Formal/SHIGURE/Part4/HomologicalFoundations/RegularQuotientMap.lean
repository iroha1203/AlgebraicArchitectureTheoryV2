import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.Cotangent

/-! # Maximal ideals under surjections of local rings (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  (f : R →+* S) (hf : Function.Surjective f)
include hf

/-- Pulling the maximal ideal back along a surjection preserves maximality. -/
theorem comap_maximal : (maximalIdeal S).comap f = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf (K := maximalIdeal S))

/-- The kernel belongs to the maximal ideal of the source. -/
theorem kernel_le_maximal : RingHom.ker f ≤ maximalIdeal R := by
  rw [← comap_maximal f hf]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
  exact Ideal.zero_mem _

/-- The maximal ideal of a local quotient is the image of the maximal ideal. -/
theorem map_maximal : (maximalIdeal R).map f = maximalIdeal S := by
  rw [← comap_maximal f hf, Ideal.map_comap_of_surjective f hf]

/-- Only the nontrivial containment needs testing in the criterion of C.2. -/
theorem intersection_iff :
    RingHom.ker f ⊓ maximalIdeal R ^ 2 = maximalIdeal R * RingHom.ker f ↔
    RingHom.ker f ⊓ maximalIdeal R ^ 2 ≤ maximalIdeal R * RingHom.ker f := by
  refine ⟨fun h => h.le, fun h => h.antisymm (le_inf Ideal.mul_le_left ?_)⟩
  rw [pow_two]
  exact Ideal.mul_mono le_rfl (kernel_le_maximal f hf)

end SHIGURE.RationalPoint
