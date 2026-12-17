import Mathlib.Algebra.Field.ZMod
import Formal.SHIGURE.Part4.Ariadne.LoopInputLayout
import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery

/-! # The specified negative shift in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

/-- The three-element field. -/
abbrev F := ZMod 3

/-- The reference reflection and identity. -/
def ops (d : Edge (SingleObj Name)) : F ≃ᵃ[F] F :=
  match d.2.2 with
  | .a => (LinearEquiv.neg F).toAffineEquiv
  | .b => 1

/-- Both words have identity linear part. -/
theorem aligned (i : cells.F) :
    (word ops (cells.left i)).linear = (word ops (cells.right i)).linear :=
  LinearEquiv.ext fun t => neg_neg t

/-- The comparison is a shift by minus one. -/
def diagram := frame ops ops cells (fun _ => -1) aligned

/-- The specified comparison acts on the original field. -/
theorem compare_shift (i : cells.F) :
    arrow (diagram.compare i) = shift F (-1) := rfl

/-- The fixed part contains no face. -/
theorem law : design.P.Fixed diagram := fun _ h => h.elim

/-- The actual repairs at arbitrary scope. -/
abbrev Repairs (S : Set design.Candidate) := Repair diagram design S

/-- Both edge corrections with their original names. -/
def values (h z : F) (d : Edge (SingleObj Name)) : F :=
  match d.2.2 with
  | .a => h
  | .b => z

/-- The entire edge function is recovered from these two entries. -/
theorem values_read (a : Edge (SingleObj Name) → F) :
    values (a (loop .a)) (a (loop .b)) = a := by
  funext d
  rcases edges d with rfl | rfl <;> rfl

end SHIGURE.Ariadne.DoubleLoop
