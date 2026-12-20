import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Rational
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Surjective

/-! # Congruences without the rational image condition

## Implementation notes

Section 21.12 and Theorem C.5. The single modulus of Part V kills
every torsion class. To see this for an arbitrary tuple of residues,
lift it with zero free coordinates, and apply Lemma C.4 to the lift.
The Chinese remainder theorem turns the separate congruences into
divisibility of the whole obstruction by that modulus. On the free
coordinates this only gives divisibility, which is weaker than zero.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p) (b : Fin q → ℤ)

local notation "M" => IntegerRegulator.modulus D
local notation "prime" => IntegerRegulator.primePart (M)

/-- The modulus from Lemma C.4 annihilates the full finite factor
of (21.17), even for tuples arising outside the rational image. -/
theorem modulus_smul_residues (y : Residues D) : (M : ℤ) • y = 0 := by
  obtain ⟨z, h⟩ := omega_surjective D (y, 0)
  have hf : free D z = 0 := congrArg Prod.snd h
  have ht : torsion D z = y := congrArg Prod.fst h
  rw [← ht, Nat.cast_smul_eq_nsmul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (order_dvd_modulus_of_free D z hf)

/-- The prime powers in Theorem C.5 give a single integral vector
whose error is a multiple of the common modulus, and conversely. -/
theorem primes_iff_multiple_error :
    (∀ j : (M).primeFactors, ∃ x : Fin p → ZMod (prime j),
      D.map (Int.castRingHom _) *ᵥ x = fun i => (b i : ZMod (prime j))) ↔
    ∃ x y, b - D *ᵥ x = (M : ℤ) • y := by
  constructor
  · intro ok
    choose s hs using ok
    exact ⟨_, _, IntegerRegulator.errorQuotient_spec D b s hs⟩
  · rintro ⟨x, y, h⟩ j
    have hz : (M : ZMod (prime j)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.ordProj_dvd M j)
    have hc := IntegerRegulator.reduce_solution D (D *ᵥ x) (ZMod (prime j)) x rfl
    refine ⟨_, hc.trans ?_⟩
    rw [sub_eq_iff_eq_add.mp h]
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, hz, zero_mul, zero_add]

/-- Before any rational test, the finite congruences exactly require
vanishing of the residues and divisibility of every free coordinate. -/
theorem primes_iff_parts :
    (∀ j : (M).primeFactors, ∃ x : Fin p → ZMod (prime j),
      D.map (Int.castRingHom _) *ᵥ x = fun i => (b i : ZMod (prime j))) ↔
    torsion D b = 0 ∧ ∃ w, free D b = (M : ℤ) • w := by
  rw [primes_iff_multiple_error]
  constructor
  · rintro ⟨x, y, h⟩
    have e := (omega_eq_zero_iff D (D *ᵥ x)).mpr ⟨x, rfl⟩
    obtain ⟨ht, hf⟩ := (omega_zero_iff_parts D _).mp e
    rw [sub_eq_iff_eq_add.mp h, map_add, map_smul, ht, add_zero,
      modulus_smul_residues, map_add, map_smul, hf, add_zero]
    exact ⟨rfl, _, rfl⟩
  · rintro ⟨ht, w, hw⟩
    obtain ⟨y, hy⟩ := omega_surjective D (0, w)
    have e : omega D (b - (M : ℤ) • y) = 0 := by
      rw [map_sub, map_smul, hy, sub_eq_zero]
      exact Prod.ext (ht.trans (smul_zero (M : ℤ)).symm) hw
    obtain ⟨x, hx⟩ := (omega_eq_zero_iff D _).mp e
    exact ⟨x, y, by rw [hx, sub_sub_cancel]⟩

end SHIGURE.IntegerAffineRepair.Obstruction
