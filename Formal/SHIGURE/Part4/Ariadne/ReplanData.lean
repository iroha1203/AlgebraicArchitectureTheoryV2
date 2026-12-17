import Formal.SHIGURE.Part4.Ariadne.PartitionRegion
import Mathlib.Data.Fintype.Defs

/-! # Deciding the new supports in Theorem 11.7

## Implementation notes

The test uses the complement of the index set inside the original
cover. An edge name may belong to the region and to the outside at once.
-/

namespace SHIGURE.Ariadne.Replan
open Quiver Partition
universe l u v s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {J : Type l} [Fintype J] (U : J → Closed K) (A : Set J)
  [DecidablePred (· ∈ A)] [∀ i, DecidablePred (· ∈ (U i).edges)]

/-- Theorem 11.7, step 5. Search all original members outside the
proposed group of children for an occurrence of this edge. -/
def outside (e : Edge V) : Bool := decide (∃ i, i ∉ A ∧ e ∈ (U i).edges)

/-- Theorem 11.7, step 5. The result is exactly the occurrence test
used in step 4, including when either side is empty. -/
theorem outside_iff (e : Edge V) :
    outside U A e = true ↔ e ∈ external U A := by
  rw [outside, decide_eq_true_eq, mem_external_iff]

/-- Step 5. Supply effective membership of the outside set to both
support tests without constructing a new cover. -/
def membership : DecidablePred (· ∈ external U A) :=
  fun e => decidable_of_iff _ (outside_iff U A e)

end SHIGURE.Ariadne.Replan
