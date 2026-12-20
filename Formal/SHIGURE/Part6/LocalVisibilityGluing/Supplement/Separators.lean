import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Failures
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Basic

/-! # Finite separation sets for the initial failures

Theorem 20.25, the sets `E_b` of (20.9).

## Implementation notes

The finite filter compares only the values of the optional readings.
In the second branch it scans the actual overlap list. Neither a bound
on possible values of a reading nor a finite table of local candidates
is needed here, because the particular failure is already given.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))
variable {e ok} [Fintype E]
variable [∀ j i, DecidableEq ((M.extra j).localValue i)]
variable [∀ j d, DecidableEq ((M.extra j).sharedValue d)]

/-- Decide if one particular addition prevents this failure. -/
instance decidableSeparates (b : M.Failure e ok) (j : J) :
    Decidable (M.Separates b j) := by
  cases b <;> unfold Separates <;> infer_instance

variable [Fintype J]

/-- The separation set of a particular failure in (20.9). -/
def separators (b : M.Failure e ok) : Finset J :=
  Finset.univ.filter (M.Separates b)

/-- Every member and only a member separates the stored pair or tuple. -/
theorem mem_separators (b : M.Failure e ok) (j : J) :
    j ∈ M.separators b ↔ M.Separates b j := by
  rw [separators, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Empty separation means every permitted additional publication
preserves this failure. -/
theorem separators_empty_iff (b : M.Failure e ok) :
    M.separators b = ∅ ↔ ∀ j, ¬ M.Separates b j := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_separators]

/-- A selected subset intersects the computed separation set precisely
when at least one of its readings separates the stored failure. -/
theorem hit_iff [DecidableEq J] (s : Finset J) (b : M.Failure e ok) :
    (s ∩ M.separators b).Nonempty ↔ ∃ j ∈ s, M.Separates b j := by
  simp only [Finset.Nonempty, Finset.mem_inter, mem_separators]

end SHIGURE.LocalVisibility.Supplement.Menu
