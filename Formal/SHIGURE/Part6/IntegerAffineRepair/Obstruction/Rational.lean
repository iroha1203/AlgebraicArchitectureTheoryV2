import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Multiples
import Formal.SHIGURE.Part5.Arithmetic.ResidueCriterion

/-! # Free obstruction and the rational image

## Implementation notes

Section 21.11, Theorem 21.25 and Lemma C.4. To pass to a field of
characteristic zero, clear the obstruction by a positive multiplier
and divide the resulting solution by it. In the other direction the
repair identity from Part V provides an integral solution for one
specified multiple. Its multiplier need not be minimal.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p) (b : Fin q → ℤ)

/-- The explicit multiplier of Lemma C.4 kills the obstruction
whenever the equation has a solution in a characteristic-zero ring. -/
theorem parts_of_solution {R : Type*} [CommRing R] [CharZero R]
    (h : ∃ x : Fin p → R, D.map (Int.castRingHom R) *ᵥ x = fun j => (b j : R)) :
    free D b = 0 ∧ addOrderOf (torsion D b) ∣ IntegerRegulator.modulus D := by
  have hx := IntegerRegulator.repair_of_range D b h
  rw [Nat.cast_smul_eq_nsmul] at hx
  exact (solves_nsmul_iff D b (IntegerRegulator.modulus_pos D)).mp ⟨_, hx⟩

/-- The free component of (21.17) tests membership in the column
space over any characteristic-zero field. -/
theorem free_eq_zero_iff_range (K : Type*) [Field K] [CharZero K] :
    free D b = 0 ↔ ∃ x : Fin p → K, D.map (Int.castRingHom K) *ᵥ x = fun j => (b j : K) := by
  refine ⟨fun h => ?_, fun h => (parts_of_solution D b h).1⟩
  obtain ⟨n, hn, x, hx⟩ := (free_eq_zero_iff_multiple D b).mp h
  refine ⟨(n : K)⁻¹ • (Int.castRingHom K ∘ x), ?_⟩
  have hc := IntegerRegulator.reduce_solution D (n • b) K x hx
  rw [Matrix.mulVec_smul, hc]
  funext j
  simp [Pi.smul_apply, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0)]

/-- Section 21.11. Rational feasibility tests the free coordinates
alone, without the pivot divisibility tests. -/
theorem free_eq_zero_iff_rational :
    free D b = 0 ↔ ∃ x : Fin p → ℚ, D.map (Int.castRingHom ℚ) *ᵥ x = fun j => (b j : ℚ) :=
  free_eq_zero_iff_range D b ℚ

/-- All free rows vanish precisely when the fixed integer identity
of Lemma C.4 holds at this right hand side. -/
theorem free_eq_zero_iff_repair :
    free D b = 0 ↔
      D *ᵥ IntegerRegulator.repair D b = (IntegerRegulator.modulus D : ℤ) • b :=
  (free_eq_zero_iff_rational D b).trans (IntegerRegulator.range_iff_repair D b ℚ)

/-- On the rational column space, the least admissible multiplier of
the input divides the single modulus from Part V. -/
theorem order_dvd_modulus_of_free (hf : free D b = 0) :
    addOrderOf (torsion D b) ∣ IntegerRegulator.modulus D :=
  (parts_of_solution D b ((free_eq_zero_iff_rational D b).mp hf)).2

end SHIGURE.IntegerAffineRepair.Obstruction
