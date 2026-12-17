import Formal.SHIGURE.Part4.Ariadne.CycleClassData

/-! # Lifting all equalities of displacement classes in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate)

/-- Once the first vertex shift is given, the initial edge determines
the other vertex shift and the displacement tests the return edge. -/
theorem lift_shift (a b : Pairs S) (s : A)
    (h : b.val.2 + T b.val.1 = a.val.2 + T a.val.1 + (s - T s)) :
    Nonempty (Shifts T a b) := by
  refine ⟨⟨(s,b.val.1 - a.val.1 + s), ?_, ?_⟩⟩
  · change b.val.1 = a.val.1 + (b.val.1 - a.val.1 + s - s)
    abel
  · change b.val.2 = a.val.2 + (s - T (b.val.1 - a.val.1 + s))
    rw [map_add, map_sub]
    exact add_right_cancel (h.trans (by abel))

/-- The projected displacement of an actual repair. -/
def invariant (a : Repairs T S) : Classes T := project T (result T S a)

/-- The image of the displacement in the cokernel is a complete
invariant, including when a permission is missing. -/
theorem same_class (a b : Repairs T S) :
    Nonempty (a ⟶ b) ↔ invariant T S a = invariant T S b := by
  rw [invariant, invariant, project_eq]
  constructor
  · rintro ⟨g⟩
    exact ⟨_,result_move T S a b g⟩
  · rintro ⟨s,h⟩
    exact (moves T S a b).nonempty_congr.mpr (lift_shift T S _ _ s h)

/-- No labels survive at object level if both operations are forbidden. -/
theorem empty_unique (a b : Repairs T ∅) : a = b := by
  apply (pairs T ∅).injective
  apply Subtype.ext
  exact Prod.ext (((pairs T ∅ a).property.1 (by simp)).trans
    ((pairs T ∅ b).property.1 (by simp)).symm) (((pairs T ∅ a).property.2 (by simp)).trans
    ((pairs T ∅ b).property.2 (by simp)).symm)

end SHIGURE.Ariadne.RoundTrip
