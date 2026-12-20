import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Examples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Multiples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Rational

/-! # Rational and integral corrections for the column of Example 21.26

## Implementation notes

For the second family of Example 21.26, division by two gives a
rational correction in the original coordinates. The rational image
criterion then computes the free part of (21.17) without selecting a
Smith basis. We compare the resulting finite test with parity and
use the equation for twice the input to determine the residue order.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction.Torsion

open Matrix

/-- Section 21.11 on the family of Example 21.26. Half of any integer
input solves both rows of the rational equation. -/
theorem rational_solution (v : ℤ) :
    D.map (Int.castRingHom ℚ) *ᵥ (fun _ => (v : ℚ) / 2) = fun i => (rhs v i : ℚ) := by
  funext i
  by_cases hi : i = 0 <;>
    simp [D, Matrix.mulVec, dotProduct, rhs_apply, hi, mul_div_cancel₀]

/-- The computed free component of Theorem 21.25 vanishes for every
input of Example 21.26, including the odd inputs. -/
theorem free_rhs (v : ℤ) : free D (rhs v) = 0 :=
  (free_eq_zero_iff_rational D (rhs v)).mpr ⟨_, rational_solution v⟩

/-- The finite observation algorithm of Theorem 21.25 gives precisely
the parity decision of Example 21.26 at the given zero offset. -/
theorem passes_rhs_iff (v : ℤ) :
    passes D 0 (residueReading D B (fun _ => v)) = true ↔ Parity.read v = 0 :=
  (passes_iff_feasible D B 0 (fun _ => v) (free_rhs v)).trans (feasible_rhs_iff v)

/-- The residue of Example 21.26 has order one at even inputs and
order two at odd inputs. This gives the least positive multiplier
admitting an integral correction. -/
theorem residue_order_rhs (v : ℤ) :
    addOrderOf (torsion D (rhs v)) = if Parity.read v = 0 then 1 else 2 := by
  have h₁ : addOrderOf (torsion D (rhs v)) = 1 ↔ Parity.read v = 0 := by
    rw [AddMonoid.addOrderOf_eq_one_iff, ← feasible_rhs_iff, ← omega_eq_zero_iff,
      omega_zero_iff_parts, and_iff_left (free_rhs v)]
  split
  next hv => exact h₁.mpr hv
  next hv =>
    have h₂ : ∃ h, D *ᵥ h = (2 : ℕ) • rhs v := by
      refine ⟨fun _ => v, (equation_iff _ _).mpr ?_⟩
      simp [rhs_apply, two_mul]
    have hd := ((solves_nsmul_iff D (rhs v) (by decide : 0 < 2)).mp h₂).2
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (h₁.not.mpr hv)

/-- Example 21.26 at two and one. Both right-hand sides lie in the
rational image, and only the first lies in the integer image. -/
theorem rational_pair :
    (∃ x, D.map (Int.castRingHom ℚ) *ᵥ x = fun i => (rhs 2 i : ℚ)) ∧
    (∃ x, D.map (Int.castRingHom ℚ) *ᵥ x = fun i => (rhs 1 i : ℚ)) ∧
    (∃ h, D *ᵥ h = rhs 2) ∧ ¬ ∃ h, D *ᵥ h = rhs 1 :=
  ⟨⟨_, rational_solution 2⟩, ⟨_, rational_solution 1⟩, positive_negative⟩

/-- In Section 21.11 rational feasibility alone cannot determine
integer feasibility, even on the family of Example 21.26. -/
theorem rational_feasibility_not_sufficient :
    ¬ Query.Sufficient
      (fun v => ∃ x, D.map (Int.castRingHom ℚ) *ᵥ x = fun i => (rhs v i : ℚ))
      (fun v => ∃ h, D *ᵥ h = rhs v) := by
  intro h
  obtain ⟨hq₂, hq₁, hz₂, hz₁⟩ := rational_pair
  exact hz₁ ((h (a := 2) (b := 1) (propext (iff_of_true hq₂ hq₁))).mp hz₂)

end SHIGURE.IntegerAffineRepair.Obstruction.Torsion
