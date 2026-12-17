import Formal.SHIGURE.Part4.Ariadne.NetworkPublicPrivate

/-! # The public relations of both pieces in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R

/-- The signs of the local right hand sides follow from the defect. -/
theorem local_target (i : Bool) :
    faceValue x y (i := i) (blocks x y i).r = if i then y else x := by
  change label R R p (-(diagram true x y).delta i) = _
  rw [map_neg]
  have h := faceDefect_table R R cells (fun _ => 0) (aligned true x y) i
  change faceDefect (tables true x y) cells (fun _ => 0) i =
    label R R p ((diagram true x y).delta i) at h
  rw [← h]
  cases i
  · rw [(defect true x y).1, neg_neg]; rfl
  · rw [(defect true x y).2, neg_neg]; rfl

/-- Exactly the rows with u+z=x survive the first quotient. -/
theorem first_public (a : Seen x y false) :
    a ∈ Fiber.relation (blocks x y false) ↔
      localValue x y a.val .e rfl + localValue x y a.val .b rfl = x := by
  rw [seen_iff, ← (face_injective x y false).eq_iff, left_d, local_target]
  rfl

/-- For the second face the public equation retains c but not a. -/
theorem second_public (a : Seen x y true) :
    a ∈ Fiber.relation (blocks x y true) ↔
      localValue x y a.val .e rfl - localValue x y a.val .b rfl +
      localValue x y a.val .c rfl = y := by
  rw [seen_iff, ← (face_injective x y true).eq_iff, right_d, local_target]
  rfl

end SHIGURE.Ariadne.Network
