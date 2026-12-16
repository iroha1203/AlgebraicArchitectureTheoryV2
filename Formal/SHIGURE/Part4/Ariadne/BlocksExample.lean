import Formal.SHIGURE.Part4.Ariadne.BlocksActual
import Formal.SHIGURE.Part4.Ariadne.PartitionTest

/-! # Internal and public contributions of two parallel loops -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks
universe u
variable (k : Type u) [Field k]

/-- The first loop is internal, and the candidate is public. -/
def loopSystem :=
  actual k (scalar_linear k) mixed ∅ boundary (frame (1 : Multiplicative k))
    (fun _ h => False.elim h)

/-- Read the face at the unique cell in the field. -/
theorem loop_difference (h : Space.C1 k mixed.P boundary (selection (Multiplicative k))) :
    scalarLabel k vertex
        ((Space.d1 k (scalar_linear k) mixed.P boundary h).val ⟨(), trivial⟩) =
      scalarLabel k vertex (h.val ⟨loopName false, trivial⟩) -
        scalarLabel k vertex (h.val ⟨loopName true, trivial⟩) := by
  let R := selection (Multiplicative k)
  let g : R.C1 := fun e => h.val ⟨e, trivial⟩
  change scalarLabel k vertex ((boundary.d1 R (boundary.cut1 R g)) ⟨(), trivial⟩) = _
  rw [boundary.d1_cut]
  change scalarLabel k vertex (R.d1 cells g ()) = _
  rw [Selection.d1_face]
  change scalarLabel k vertex (R.T g (loop false) - R.T g (loop true)) = _
  rw [map_sub, loop, loop, Selection.T_edge, Selection.T_edge]
  rfl

/-- The internal edge alone has nonzero image, even in characteristic two. -/
theorem loop_private :
    let x := (Partition.split k mixed ∅ boundary _ (twoValues (1 : k) 0)).1
    (loopSystem k).D x ≠ 0 := by
  intro x h
  have hh := loop_difference k x.val
  have he : Space.d1 k (scalar_linear k) mixed.P boundary x.val = 0 := by
    change Space.d1 k (scalar_linear k) mixed.P boundary (x.val + 0) = 0 at h
    rwa [add_zero] at h
  rw [he, x.property ⟨loopName true, trivial⟩
    (fun hi => Partition.exclusive mixed ∅ _ hi mixed_split.2)] at hh
  change scalarLabel k vertex 0 = scalarLabel k vertex (x.val.val ⟨loopName false, trivial⟩) - _ at hh
  rw [map_zero, sub_zero] at hh
  exact one_ne_zero (hh.trans (split_labels (1 : k) 0).1).symm

end SHIGURE.Ariadne.ReferenceExample
