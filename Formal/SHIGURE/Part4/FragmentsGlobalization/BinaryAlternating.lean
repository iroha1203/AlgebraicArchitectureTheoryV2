import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryQuotient

/-! # The alternating geometric series of Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

open CountableTower

/-- Start the series again two entries later. -/
theorem periodic : remainder alternating 2 = total alternating := by
  apply congrArg total
  funext n
  simp only [alternating]
  rw [show (2+n)%2 = n%2 by omega]

/-- The two initial recurrence identities fix the sign of the geometric sum. -/
theorem triple : 3 * total alternating = -1 := by
  have zero : remainder alternating 0 = total alternating := by simp [remainder]
  have p := recurrence alternating 0
  have q := recurrence alternating 1
  rw [zero,show alternating 0 = 1 from rfl,Int.cast_one] at p
  rw [periodic,show alternating 1 = 0 from rfl,Int.cast_zero] at q
  rw [sub_eq_zero.mp q] at p
  calc
    3 * total alternating =
        -(total alternating - 2 * (2 * total alternating)) := by ring
    _ = -1 := by rw [p]

/-- The specified value in the ambient 2-adic field. -/
theorem value : (total alternating : ℚ_[2]) = -1 / 3 := by
  rw [eq_div_iff (by norm_num : (3 : ℚ_[2]) ≠ 0),mul_comm]
  have h := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) triple
  change (↑((3 : ℤ_[2]) * total alternating) : ℚ_[2]) = ↑(-1 : ℤ_[2]) at h
  rw [PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_one] at h
  exact h

/-- The image remains nonzero after taking the quotient. -/
theorem nonzero : project (total alternating) ≠ 0 := by
  rw [← comparison_apply]
  exact fun e => alternating_class_ne_zero (comparison.injective (e.trans (map_zero _).symm))

end SHIGURE.Binary
