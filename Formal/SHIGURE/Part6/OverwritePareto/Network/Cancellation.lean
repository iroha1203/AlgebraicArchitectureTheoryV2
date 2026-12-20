import Formal.SHIGURE.Part6.OverwritePareto.Network.Parallel

/-! # Cancellation and its loss in Example 21.29

## Implementation notes

Compute the effective input action on all three designations. For the
middle one, even the two inputs zero and one share no answer. The additive
correction calculation uses the original map of Construction 21.1 on
the same network, so it retains the cancellation at every input.
-/

namespace SHIGURE.Ariadne.Overwrite.Parallel
open Quiver Network
open scoped SHIGURE.Ariadne.Overwrite
universe u
variable (R : Type u) [CommRing R]

/-- The untouched shifts enter with opposite signs in the effective matrix. -/
theorem effective (K : Finset (Edge Unit)) (v : R) :
    (data R).overwriteB K v () =
      retained R R K ((data R).T v) g - retained R R K ((data R).T v) f := by
  change -(0 : R) - ((0 + retained R R K ((data R).T v) f) -
    (0 + retained R R K ((data R).T v) g)) = _
  rw [neg_zero, zero_sub, zero_add, zero_add, neg_sub]

/-- Initially the two appearances of the parameter cancel. -/
theorem effective_none : (data R).overwriteB noneSet = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  cases i
  rw [effective, retained_out R _ _ g (by decide), retained_out R _ _ f (by decide)]
  exact sub_self v

/-- The middle designation loses exactly the first appearance of the parameter. -/
theorem effective_first (v : R) : (data R).overwriteB first v () = v := by
  rw [effective, retained_out R _ _ g (by decide), retained_mem R _ _ f (by decide), sub_zero]
  rfl

/-- Replacing both operations removes the whole input operator. -/
theorem effective_both : (data R).overwriteB both = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  cases i
  rw [effective, retained_mem R _ _ g (by decide), retained_mem R _ _ f (by decide), sub_zero]
  rfl

/-- In particular, over the two-element field the two inputs do not
share any admissible assignment when the first edge alone is written. -/
theorem no_common_first [Nontrivial R] (a : ↥first → R) :
    ¬ ((data R).Laws first a 0 ∧ (data R).Laws first a 1) := by
  rw [first_iff, first_iff]
  exact fun h => zero_ne_one (h.1.symm.trans h.2)

/-- Writing both edges permits the same zero answer on all inputs. -/
theorem common_both (v : R) : (data R).Laws both 0 v :=
  (both_iff R 0 v).mpr rfl

/-- The defect of the original operations vanishes before any additive correction. -/
theorem delta_zero (v : R) : (data R).delta v = 0 := by
  funext i
  cases i
  rw [Primitives.delta, signedDefect_apply]
  change (0 + 0) + (0 + (data R).translations v f) - (0 + (data R).translations v g) = 0
  simp only [translations, zero_add, sub_self]

/-- The additive correction equation of Construction 21.1 on this very
same input is independent of the common unknown shift. -/
theorem correction_iff (h : Edge Unit → R) (v : R) :
    (∀ i x, (data R).compare v i
        (evaluate (data R).M ((data R).translations v + h) (cells.left i) x) =
      evaluate (data R).M ((data R).translations v + h) (cells.right i) x) ↔
      h f - h g = 0 := by
  refine (corrected_laws_iff (data R).M cells ((data R).translations v)
    ((data R).comparisons v) h (align R)).trans ?_
  change faceMap (data R).M cells h = -(data R).delta v ↔ _
  rw [delta_zero, neg_zero]
  have eq : faceMap (data R).M cells h () = h f - h g := by
    change 0 + h f - (0 + h g) = _
    rw [zero_add, zero_add]
  constructor
  · intro hx
    rw [← eq, hx]
    rfl
  · intro hx
    funext i
    cases i
    exact eq.trans hx

/-- Zero additive correction works on the entire input set. -/
theorem correction_zero (v : R) :
    ∀ i x, (data R).compare v i
        (evaluate (data R).M ((data R).translations v + 0) (cells.left i) x) =
      evaluate (data R).M ((data R).translations v + 0) (cells.right i) x :=
  (correction_iff R 0 v).mpr (sub_self 0)

end SHIGURE.Ariadne.Overwrite.Parallel
