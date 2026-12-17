import Formal.SHIGURE.Part4.Ariadne.NetworkRowsDifferential

/-! # Coordinate tuples of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- Slot order is e, a, b, c, as in the table of Example 11.14. -/
abbrev Quad := F × F × F × F

/-- Record exactly the two face equations and the forbidden zeros. -/
def Pass (reflect : Bool) (x y : F) (S : Set design.Candidate) (q : Quad) : Prop :=
  let (u,h,z,v) := q
  (b ∉ S → z = 0) ∧ (c ∉ S → v = 0) ∧ u + z = x ∧
    (if reflect then u - z + v else u + 2 * h + z + v) = y

/-- The solution set, also meaningful at inconsistent inputs. -/
abbrev Answers (reflect : Bool) (x y : F) (S : Set design.Candidate) :=
  {q : Quad // Pass reflect x y S q}

/-- The actual groupoid at that same input. -/
abbrev Repairs (reflect : Bool) (x y : F) (S : Set design.Candidate) :=
  Repair (diagram reflect x y) design S

/-- At zero correction the actual equations hold at the origin
and fail immediately after the update in Example 11.14. -/
theorem zero_test :
    Pass true 0 0 ∅ (0,0,0,0) ∧ ¬ Pass true 0 1 ∅ (0,0,0,0) := by
  simp [Pass]

end SHIGURE.Ariadne.Network
