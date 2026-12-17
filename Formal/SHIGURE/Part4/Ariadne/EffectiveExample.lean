import Formal.SHIGURE.Part4.Ariadne.EffectiveCheck
import Formal.SHIGURE.Part4.Ariadne.EliminateExample

/-! # A pair of equal components under simultaneous vertex translations -/

namespace SHIGURE.Ariadne.Effective
open Blocks
variable (k : Type*) [Field k]

/-- Theorem 11.7, step 5 test. The internal and public coordinates must
coincide, and a vertex label adds the same amount to each. -/
def diagonal : System k k k k k where
  D := LinearMap.id
  F := -LinearMap.id
  a := LinearMap.id
  c := LinearMap.id
  r := 0
  chain b := add_neg_cancel b

variable [DecidableEq k]

/-- The supplied unit bases yield an effective lift for this instance
of (11.9). The same transformation applies at every public value. -/
theorem diagonal_prepare :
    prepare (diagonal k) [1] [LinearMap.id] = LinearMap.id := Eliminate.unit_pivot k

/-- Theorem 11.7, step 5. The computed primitive test rejects precisely
unequal inputs over any effective field. -/
theorem diagonal_test (x z : k) :
    primitive (diagonal k) [LinearMap.id] (x, z) = true ↔ x = z := by
  simp [primitive, equal, diagonal, ← sub_eq_add_neg, sub_eq_zero]

/-- The test in (11.9) accepts every public value but rejects any
nonzero private freedom, since the internal map is injective. -/
theorem diagonal_valid (z x : k) :
    valid (diagonal k) (prepare (diagonal k) [1] [LinearMap.id])
      [LinearMap.id] (z, x) = true ↔ x = 0 := by
  rw [diagonal_prepare]
  simp [valid, equal, diagonal]

/-- Theorem 11.7, step 5. Translating the public value by b is accepted
for exactly the label b, using the computed transformation. -/
theorem diagonal_arrow (z b c : k) :
    reident (diagonal k) (prepare (diagonal k) [1] [LinearMap.id])
      [LinearMap.id] [LinearMap.id] (z, 0) (z + b, 0) c = true ↔ b = c := by
  rw [diagonal_prepare]
  simp [reident, equal, target, diagonal]

/-- Step 5 test for nonfaithful actions. Keep the same diagonal
equation but allow every scalar label to act trivially. -/
def inactive : System k k k k k where
  D := LinearMap.id
  F := -LinearMap.id
  a := 0
  c := 0
  r := 0
  chain _ := by simp

/-- The finite check in (11.10) accepts both 0 and 1 at the very
same point in this example. More generally it accepts every label. -/
theorem every_label (z b : k) :
    reident (inactive k) (prepare (inactive k) [1] [LinearMap.id])
      [LinearMap.id] [LinearMap.id] (z, 0) (z, 0) b = true := by
  simp [reident, equal, target, inactive]

end SHIGURE.Ariadne.Effective
