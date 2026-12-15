import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Regular

/-! # Lifting the domain property across a parameter (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- If a parameter avoids the minimal primes and generates a prime ideal,
a minimal prime below it is divisible by the parameter and vanishes. -/
theorem domain_of_prime_parameter {x : R} (hx : x ∈ maximalIdeal R)
    (ha : ∀ p ∈ minimalPrimes R, x ∉ p) (hp : (Ideal.span {x}).IsPrime) :
    IsDomain R := by
  obtain ⟨p, hmin, hle⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal R) ≤ Ideal.span {x} from bot_le)
  have hprime := Ideal.minimalPrimes_isPrime hmin
  have he : p = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
      (IsNoetherian.noetherian _)
    · intro y hy
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hle hy)
      have hz := (hprime.mem_or_mem hy).resolve_left (ha p hmin)
      exact Submodule.smul_mem_smul hx hz
    · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
  rw [he] at hprime
  exact IsDomain.of_bot_isPrime R

end SHIGURE.RationalPoint
