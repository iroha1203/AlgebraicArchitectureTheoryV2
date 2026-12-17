import Formal.SHIGURE.Part4.Ariadne.ListingLabels
import Formal.SHIGURE.Part4.Ariadne.EffectiveExample

/-! # Enumeration on a diagonal and on a system with no solutions -/

namespace SHIGURE.Ariadne.Listing
open Blocks Effective
variable (k : Type*) [Field k]

/-- Step 5 test. A zero differential and a nonzero demand give an
empty public relation, even with unrestricted internal freedom. -/
def inconsistent : System k k k k k where
  D := 0
  F := 0
  r := 1
  a := 0
  c := 0
  chain _ := by simp

variable [Fintype k] [DecidableEq k]

/-- Step 5. Both algorithms return the empty set on this input.
There is no default solution at the origin. -/
theorem no_pairs :
    let A := inconsistent k
    let T := prepare A [1] [LinearMap.id]
    direct A [LinearMap.id] = ∅ ∧ reduced A T [LinearMap.id] = ∅ := by
  intro A T
  simp [A, direct, reduced, primitive, valid, equal, inconsistent, zero_ne_one]

/-- Step 5. Every diagonal solution occurs, while the second
component of its encoding has to vanish. -/
theorem diagonal_pairs (x z : k) :
    let A := diagonal k
    let T := prepare A [1] [LinearMap.id]
    ((x, z) ∈ direct A [LinearMap.id] ↔ x = z) ∧
      ((z, x) ∈ reduced A T [LinearMap.id] ↔ x = 0) := by
  simp [direct, reduced, diagonal_test, diagonal_valid]

/-- Step 5. At this point of a nonfaithful action all field elements
occur as distinct labels of automorphisms. -/
theorem all_labels (z : k) :
    let A := inactive k
    let T := prepare A [1] [LinearMap.id]
    labels A T [LinearMap.id] [LinearMap.id] (z, 0) (z, 0) = Finset.univ := by
  intro A T
  exact Finset.filter_true_of_mem fun b _ => every_label k z b

end SHIGURE.Ariadne.Listing
