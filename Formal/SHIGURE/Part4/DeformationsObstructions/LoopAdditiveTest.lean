import Formal.SHIGURE.Part4.DeformationsObstructions.LoopRecovery
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTripleExample

/-! # Signed corrections on a repeated cover in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
namespace Test
open SHIGURE.Banded.Test

/-- The loop produced by a unit translation is nontrivial. -/
theorem unit_loop : around (constant 1) (overlap_le repeated firstThree 0)
    (overlap_le repeated firstThree 1) (overlap_le repeated firstThree 2) ≠ 1 := by
  rw [discrepancy standard,constant_defect]
  intro h
  exact (one_ne_zero : (1 : ℤ) ≠ 0)
    (congrArg Multiplicative.toAdd ((identify standard _).injective (h.trans
      (map_one _).symm)))

/-- Leaving every edge unchanged fails the ordered test. -/
theorem unchanged_fails : ¬ Ordered (constant 1) (additive standard 0) := by
  rw [ordered_iff,correct_additive]
  have e : (constant 1).adjust standard 0 = constant 1 := by
    funext s
    change (0 : ℤ) + 1 = 1
    exact zero_add _
  rw [e]
  exact incoherent_one

/-- Subtract one on each double intersection to remove all loops. -/
theorem negative : Ordered (constant 1) (additive standard (fun _ => (-1 : ℤ))) := by
  rw [ordered_iff,correct_additive]
  have e : (constant 1).adjust standard (fun _ => (-1 : ℤ)) = constant 0 := by
    funext s
    change (-1 : ℤ) + 1 = 0
    exact neg_add_cancel _
  rw [e]
  exact coherent_zero

end Test

end SHIGURE.Banded.Loop
