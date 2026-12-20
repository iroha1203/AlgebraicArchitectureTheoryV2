import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.AffinePrimes
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.RationalCases
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum

/-! # Testing parity with the actual modulus of the column in Example 21.26

## Implementation notes

Sections 21.11 and 21.12. The modulus of Part V is obtained from the
nonzero factor of the characteristic polynomial of the Gram matrix.
Here it is four. In contrast, the residue obstruction has order at
most two. For every input (v,0) the full family of prime power tests
therefore has the same answer as the single observed parity.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction.Torsion

open Matrix
local notation "M" => IntegerRegulator.modulus D
local notation "prime" => IntegerRegulator.primePart (M)

open IntegerRegulator Polynomial in
/-- Lemma C.4 on the column of Example 21.26. -/
theorem modulus_eq_four : IntegerRegulator.modulus D = 4 := by
  have hp : (gram D).charpoly = (X - C 4) * X := by
    rw [Matrix.charpoly_fin_two]
    norm_num [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, gram_eq,
      Matrix.mul_apply, D, sub_mul, sq]
  have h : ¬ IsRoot (X - C 4 : ℤ[X]) 0 := by norm_num [IsRoot.def]
  have hm : ((X - C 4 : ℤ[X]) * X).rootMultiplicity 0 = 1 := by
    simpa only [map_zero, sub_zero, pow_one, rootMultiplicity_eq_zero h, zero_add] using
      rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := 1) (monic_X_sub_C (4 : ℤ)).ne_zero
  rw [IntegerRegulator.modulus_eq, constantTerm_eq, reduced_eq, hp, hm, pow_one,
    mul_comm, mul_divByMonic_cancel_left _ monic_X]
  norm_num

/-- The prime table here really contains the prime two. -/
theorem two_in_table : 2 ∈ (M).primeFactors := by
  rw [modulus_eq_four]
  exact Nat.prime_two.mem_primeFactors (by decide) (by decide)

/-- On every input of the original family the prime tests are
equivalent to parity, as is the invariant-factor observation. -/
theorem primes_rhs_iff (v : ℤ) :
    (∀ j : (M).primeFactors, ∃ x : Fin 1 → ZMod (prime j),
      D.map (Int.castRingHom _) *ᵥ x = fun i => (rhs v i : ZMod (prime j))) ↔
      Parity.read v = 0 :=
  (passes_iff_primes D B 0 (fun _ => v) (free_rhs v)).symm.trans (passes_rhs_iff v)

/-- The least possible multiplier for an odd input is strictly less
than the common modulus of Lemma C.4. -/
theorem strict_multiplier : addOrderOf (torsion D (rhs 1)) = 2 ∧ 2 < M := by
  rw [modulus_eq_four, residue_order_rhs]
  norm_num [Parity.read]

end SHIGURE.IntegerAffineRepair.Obstruction.Torsion
