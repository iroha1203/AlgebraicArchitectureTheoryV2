import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Rational

/-! # Comparing invariant factors with the prime powers of Theorem C.5

## Implementation notes

Theorem 21.25 and the closing comparison of Section 21.12. First
combine both tests on a single right hand side with no feasibility
assumption. Only after restricting to the rational column space can
one drop the free test. The primes here divide the modulus from Part V.
They need not be the pivot divisors of (21.16).
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p) (b : Fin q → ℤ)

local notation "M" => IntegerRegulator.modulus D
local notation "prime" => IntegerRegulator.primePart (M)

/-- Theorem C.5 with the rational test replaced by the vanishing of
the free part of the computed obstruction. -/
theorem feasible_iff_free_and_primes :
    (∃ x, D *ᵥ x = b) ↔ free D b = 0 ∧
      ∀ j : (M).primeFactors, ∃ x : Fin p → ZMod (prime j),
        D.map (Int.castRingHom _) *ᵥ x = fun i => (b i : ZMod (prime j)) := by
  rw [IntegerRegulator.repair_iff_finite D b ℚ, free_eq_zero_iff_rational]

/-- On the rational image, vanishing of all invariant-factor residues
is equivalent to the independent congruences indexed by the prime table. -/
theorem torsion_zero_iff_primes (hf : free D b = 0) :
    torsion D b = 0 ↔
      ∀ j : (M).primeFactors, ∃ x : Fin p → ZMod (prime j),
        D.map (Int.castRingHom _) *ᵥ x = fun i => (b i : ZMod (prime j)) := by
  have h := feasible_iff_free_and_primes D b
  rw [← omega_eq_zero_iff, omega_zero_iff_parts, and_iff_left hf, and_iff_right hf] at h
  exact h

/-- The same comparison with the maximal prime powers specified by
divisibility and nondivisibility, as in the statement of Theorem C.5. -/
theorem torsion_zero_iff_prime_powers (hf : free D b = 0) :
    torsion D b = 0 ↔
      ∀ r e : ℕ, r.Prime → 0 < e → r ^ e ∣ M → ¬ r ^ (e + 1) ∣ M →
        ∃ x : Fin p → ZMod (r ^ e), D.map (Int.castRingHom _) *ᵥ x =
          fun i => (b i : ZMod (r ^ e)) := by
  have h := IntegerRegulator.repair_iff_prime_powers D b ℚ
  rw [← omega_eq_zero_iff, omega_zero_iff_parts, and_iff_left hf,
    and_iff_right ((free_eq_zero_iff_rational D b).mp hf)] at h
  exact h

/-- If the modulus is one there is no congruence to check, even when
the free part of the entire cokernel is nonzero. -/
theorem feasible_iff_free_of_modulus_one (h : M = 1) :
    (∃ x, D *ᵥ x = b) ↔ free D b = 0 :=
  (IntegerRegulator.repair_iff_of_one D b ℚ h).trans (free_eq_zero_iff_rational D b).symm

end SHIGURE.IntegerAffineRepair.Obstruction
