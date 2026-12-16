import Formal.SHIGURE.Part4.Ariadne.PartitionValues
import Formal.SHIGURE.Part4.Ariadne.PartitionExample

/-! # Reading the same loop before and after a change of support -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Partition
universe u
variable {k : Type u} [Field k]

/-- Independent values on the two parallel edges with a common target. -/
def twoValues (a b : k) :
    Space.C1 k mixed.P boundary (selection (Multiplicative k)) :=
  ⟨fun e => coordinate e.val.2.1 (Multiplicative.ofAdd (if (e.val.2.2 : Bool) then b else a)),
    (Piece.mem_relative _ _ _).mpr fun _ h => False.elim h⟩

/-- The two projections recover different coordinates, preserving their names. -/
theorem split_labels (a b : k) :
    let p := Partition.split k mixed ∅ boundary _ (twoValues a b)
    scalarLabel k vertex (p.1.val.val ⟨loopName false, trivial⟩) = a ∧
      scalarLabel k vertex (p.2.val.val ⟨loopName true, trivial⟩) = b := by
  dsimp only
  rw [private_value k mixed ∅ boundary _ _ _ mixed_split.1,
    candidate_value k mixed ∅ boundary _ _ _ (show loopName true ∈ mixed.candidates from rfl)]
  exact ⟨rfl, rfl⟩

/-- When the first loop is shared its original value moves to the public factor. -/
theorem shared_label (a b : k) :
    let p := Partition.split k mixed firstLoop.edges boundary _ (twoValues a b)
    scalarLabel k vertex (p.2.val.val ⟨loopName false, trivial⟩) = a := by
  dsimp only
  rw [shared_value k mixed firstLoop.edges boundary _ _ _
    (show loopName false ∈ firstLoop.edges from rfl)]
  rfl

end SHIGURE.Ariadne.ReferenceExample
