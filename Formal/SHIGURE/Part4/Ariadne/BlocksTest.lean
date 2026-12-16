import Formal.SHIGURE.Part4.Ariadne.BlocksFinite
import Formal.SHIGURE.Part4.Ariadne.BlocksExample

/-! # Testing a section on a nonzero image of the loop differential -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks
universe u
variable (k : Type u) [Field k]

/-- Apply the finite construction to this actual two-loop system. -/
def loopSection : Section (k := k)
    (X := Partition.Private k mixed ∅ boundary (selection (Multiplicative k)))
    (V := Space.C2 k mixed.P boundary (selection (Multiplicative k))) (loopSystem k).D := by
  letI := scalar_finite k
  exact finiteSection k (scalar_linear k) mixed ∅ boundary (frame (1 : Multiplicative k))
    (fun _ h => False.elim h) CellExample.cells_isFinite

/-- The selected section solves a nonzero face demand, which zero cannot solve. -/
theorem loop_test :
    ∃ y : LinearMap.range (loopSystem k).D,
      (loopSystem k).D ((loopSection k).lift y) = y.val ∧ (loopSystem k).D 0 ≠ y.val := by
  let x := (Partition.split k mixed ∅ boundary _ (twoValues (1 : k) 0)).1
  refine ⟨(loopSystem k).D.rangeRestrict x, (loopSection k).right _, ?_⟩
  rw [map_zero]
  exact Ne.symm (loop_private k)

end SHIGURE.Ariadne.ReferenceExample
