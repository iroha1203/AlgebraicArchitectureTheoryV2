import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.AffinePrimes
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Modular
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Multiples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.OffImage
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.PrimeCases
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.PrimePowers
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Rational
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.RationalCases
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.ZeroCases

/-! # Kernel audit for the rational image and the prime power tests -/

namespace SHIGURE.AxiomAudit.Part6RationalObstruction

open IntegerAffineRepair.Obstruction Matrix

/-- Section 21.11. The same free row test covers every rational right hand
side obtained by changing coefficients from the indicated integer input. -/
theorem check_rational {p q : ℕ} (D : Smith.Mat ℤ q p) (b : Fin q → ℤ) :
    free D b = 0 ↔ ∃ x : Fin p → ℚ, D.map (Int.castRingHom ℚ) *ᵥ x = fun i => (b i : ℚ) :=
  free_eq_zero_iff_rational D b

/-- The modulus in the congruence test is not the order at the odd input. -/
theorem check_column :
    addOrderOf (torsion Torsion.D (Torsion.rhs 1)) = 2 ∧
      2 < IntegerRegulator.modulus Torsion.D :=
  Torsion.strict_multiplier

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerAffineRepair.Obstruction.passes_iff_primes,
  SHIGURE.IntegerAffineRepair.Obstruction.rational_family_iff_rows,
  SHIGURE.IntegerAffineRepair.Obstruction.primes_sufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.modulus_smul_residues,
  SHIGURE.IntegerAffineRepair.Obstruction.primes_iff_multiple_error,
  SHIGURE.IntegerAffineRepair.Obstruction.primes_iff_parts,
  SHIGURE.IntegerAffineRepair.Obstruction.residue_order_pos,
  SHIGURE.IntegerAffineRepair.Obstruction.solves_nsmul_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.least_multiplier,
  SHIGURE.IntegerAffineRepair.Obstruction.free_eq_zero_iff_multiple,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.congruences_without_rational,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.zero_residues_without_congruences,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.modulus_eq_four,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.two_in_table,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.primes_rhs_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.strict_multiplier,
  SHIGURE.IntegerAffineRepair.Obstruction.feasible_iff_free_and_primes,
  SHIGURE.IntegerAffineRepair.Obstruction.torsion_zero_iff_primes,
  SHIGURE.IntegerAffineRepair.Obstruction.torsion_zero_iff_prime_powers,
  SHIGURE.IntegerAffineRepair.Obstruction.feasible_iff_free_of_modulus_one,
  SHIGURE.IntegerAffineRepair.Obstruction.parts_of_solution,
  SHIGURE.IntegerAffineRepair.Obstruction.free_eq_zero_iff_range,
  SHIGURE.IntegerAffineRepair.Obstruction.free_eq_zero_iff_rational,
  SHIGURE.IntegerAffineRepair.Obstruction.free_eq_zero_iff_repair,
  SHIGURE.IntegerAffineRepair.Obstruction.order_dvd_modulus_of_free,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.rational_solution,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.free_rhs,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.passes_rhs_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.residue_order_rhs,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.rational_pair,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.rational_feasibility_not_sufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.torsion_zero_of_modulus_one,
  SHIGURE.IntegerAffineRepair.Obstruction.zero_parts,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.free_pair
]

end SHIGURE.AxiomAudit.Part6RationalObstruction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RationalObstruction
