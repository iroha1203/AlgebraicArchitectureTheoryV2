import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourInput
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Image
import Formal.SHIGURE.Part6.RepairObservation.Linear.Diagonal

/-! # Comparing the actual frozen test to the diagonal problem

## Implementation notes

The inputs are all defects in the full image. Identification with the
two scalar readings intertwines the test of Theorem 21.17 with the
diagonal equation of Example 21.7, before any observations are chosen.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Four
open Quiver AffineTower Network
variable (x y : F)
local notation "T" => ops true x y
local notation "𝓡" => selection T T
local notation "lin" => scalar T T
open SHIGURE.Correction.Diagonal

/-- The full signed equation in the two face coordinates. -/
theorem repair_iff (S : Set design.Candidate) (h : Cochains x y S) (d : Input x y) :
    design.d1 𝓡 S h = -d.val ↔ matrix (read x y S h) = inputs x y d := by
  rw [inputs_apply, ← differential, ← map_neg, (faceMap_injective x y).eq_iff]
  rfl

/-- With both candidates frozen, exactly the diagonal right hand sides occur. -/
theorem empty_test (d : Input x y) :
    decision design ∅ F lin d = 0 ↔ (inputs x y d).2 = (inputs x y d).1 := by
  rw [decision_repair_iff]
  constructor
  · rintro ⟨h, he⟩
    have e := (repair_iff x y ∅ h d).mp he
    obtain ⟨hz, hw⟩ := support x y ∅ h
    rw [← e]
    simp only [matrix, hz (by simp), hw (by simp), add_zero, sub_zero]
  · intro hd
    obtain ⟨h, e⟩ := read_lift x y ∅ ((inputs x y d).1, 0, 0, 0)
      (fun _ => rfl) (fun _ => rfl)
    refine ⟨h, (repair_iff x y ∅ h d).mpr ?_⟩
    rw [e]
    exact Prod.ext (add_zero _) (by simp only [matrix, sub_zero, add_zero, hd])

/-- The single linear functional y − x is the native residual decision test. -/
theorem difference_test (d : Input x y) :
    decision design ∅ F lin d = 0 ↔ difference F (inputs x y d) = 0 :=
  (empty_test x y d).trans sub_eq_zero.symm

/-- On every promised defect this is precisely the problem of Example 21.7. -/
theorem diagonal_test (d : Input x y) :
    decision design ∅ F lin d = 0 ↔ (problem F).Solvable (inputs x y d) :=
  (empty_test x y d).trans (solvable F _ _).symm

/-- At the actual supplied operation values the condition is the displayed equality. -/
theorem actual_test : decision design ∅ F lin (actual x y) = 0 ↔ y - x = 0 := by
  rw [difference_test, inputs_actual, difference_apply]

end SHIGURE.Ariadne.Conservation.Four
