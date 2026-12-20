import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Residues
import Mathlib.GroupTheory.OrderOfElement

/-! # Which multiples of a right hand side have integral corrections?

## Implementation notes

Sections 21.11 and 21.12. Apply the two projections in (21.17) to a
positive multiple. The free coordinates lie in a torsion-free group.
The finite coordinates have a positive additive order, including order
one for the zero tuple and for the empty tuple. Thus the latter order
is the least positive multiplier when any multiplier works.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p) (b : Fin q → ℤ)

/-- The finite coordinates of the obstruction always have positive order. -/
theorem residue_order_pos : 0 < addOrderOf (torsion D b) := by
  letI := finite_residues D
  exact addOrderOf_pos _

/-- For positive multipliers, the two tests are independent of the
chosen multiple except for divisibility by the order of the residue. -/
theorem solves_nsmul_iff {n : ℕ} (hn : 0 < n) :
    (∃ x, D *ᵥ x = n • b) ↔ free D b = 0 ∧ addOrderOf (torsion D b) ∣ n := by
  rw [← omega_eq_zero_iff, omega_zero_iff_parts, map_nsmul, map_nsmul,
    addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_zero_iff_right (a := free D b) hn.ne', and_comm]

/-- When the free part vanishes, the order is itself attained, and
divides every positive multiplier admitting an integral repair. -/
theorem least_multiplier (h : free D b = 0) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ x, D *ᵥ x = n • b} (addOrderOf (torsion D b)) := by
  have hp := residue_order_pos D b
  exact ⟨⟨hp, (solves_nsmul_iff D b hp).mpr ⟨h, dvd_refl _⟩⟩, fun n hn =>
    Nat.le_of_dvd hn.1 ((solves_nsmul_iff D b hn.1).mp hn.2).2⟩

/-- Section 21.11. The rational saturation of the integer image,
expressed by existence of an integral solution after clearing denominators. -/
theorem free_eq_zero_iff_multiple :
    free D b = 0 ↔ ∃ n : ℕ, 0 < n ∧ ∃ x, D *ᵥ x = n • b := by
  constructor
  · exact fun h => ⟨_, (least_multiplier D b h).1⟩
  · rintro ⟨_, hn, hx⟩
    exact ((solves_nsmul_iff D b hn).mp hx).1

end SHIGURE.IntegerAffineRepair.Obstruction
