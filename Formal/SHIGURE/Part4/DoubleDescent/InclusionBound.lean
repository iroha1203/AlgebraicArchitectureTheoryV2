import Formal.SHIGURE.Part4.DoubleDescent.InclusionPairs
import Mathlib.Order.Bounds.Basic

/-!
# Chosen overlaps as greatest lower bounds

The base of Definition 10.2 only needs a preorder. We choose intersections
so that the two legs are Chapter 3's original inclusions even when a
greatest lower bound is unique only up to equivalence of contexts.
-/

namespace SHIGURE.Inclusion
variable {C : Type*} [Preorder C]

/-- The chosen intersection has mathlib's greatest lower bound property. -/
theorem Meets.isGLB (m : Meets C) (X Y : C) : IsGLB {X, Y} (m.inter X Y) := by
  constructor
  · rintro Z (rfl | h)
    · exact m.left _ _
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact m.right _ _
  · intro Z h
    exact m.inside (h (by simp : X ∈ ({X, Y} : Set C))) (h (by simp : Y ∈ ({X, Y} : Set C)))

end SHIGURE.Inclusion
