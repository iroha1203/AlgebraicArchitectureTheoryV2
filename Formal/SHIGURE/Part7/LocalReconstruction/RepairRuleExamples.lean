import Formal.SHIGURE.Part7.LocalReconstruction.RepairAffineNetwork

/-! # Tests for primitive operations and their comparison graphs in Theorem 22.5

## Implementation notes

Keep the forbidden edge and the same vertex label in both tests of the
order-three example. With the reference operations unchanged, the displayed
operation fails the actual forbidden edge equation. The comparison test
uses a graph which sends every origin to the origin but fails equivariance.
-/

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory SHIGURE.Ariadne ActionData ActionRule ThreeExample

attribute [local instance] ActionRule.output

/-- The original operations with their shift form an admissible table. -/
noncomputable def exampleTable : Table frame layout ∅ selection.A where
  ops := MapTable.read (Carried.original changeAtTarget)
  tags := Tables.read (Carried.shift changeAtTarget)
  valid := by
    have he : (MapTable.read (Carried.original changeAtTarget) :
        EdgeTable selection).apply = Carried.original changeAtTarget := by
      funext i a
      rw [MapTable.apply_read]
    rw [he]
    exact Carried.allowed changeAtTarget

/-- Only the original operation graph admits a table with this label and reference. -/
theorem operation_tests :
    (∃ A : Table frame layout ∅ selection.A,
      A.ops = MapTable.read (Carried.original changeAtTarget) ∧ A.tags = exampleTable.tags) ∧
    ¬ ∃ A : Table frame layout ∅ selection.A,
      A.ops = MapTable.read (Carried.displayed changeAtTarget) ∧ A.tags = exampleTable.tags := by
  refine ⟨⟨exampleTable, rfl, rfl⟩, ?_⟩
  rintro ⟨A, h, _⟩
  have hz := A.valid.pinned.2 candidate (fun h => h) 0
  rw [h, MapTable.apply_read] at hz
  exact forbidden_graph.2 (hz.trans (map_zero _))

/-- The diagonal graph passes the comparison tests. The constant zero graph
fails on the target carrier at the nonzero displayed response. -/
theorem comparison_tests :
    (∃ f : Table.Hom exampleTable exampleTable, f.graph = MapTable.read (fun _ a => a)) ∧
    ¬ ∃ f : Table.Hom exampleTable exampleTable, f.graph = MapTable.read (fun _ _ => 0) := by
  refine ⟨⟨Table.Hom.identity exampleTable, rfl⟩, ?_⟩
  rintro ⟨f, hf⟩
  have he := f.equivariant edge.2.1 (Carried.displayed changeAtTarget edge 0) 0
  rw [hf, MapTable.apply_read, MapTable.apply_read, add_zero] at he
  exact forbidden_graph.2 he.symm

namespace Example

/-- On the affine network a public row survives at the original input. The
prescribed update leaves no such row, even with the private entry forgotten. -/
theorem public_tests : Nonempty (PublicRow 0 0 ∅) ∧ ¬ Nonempty (PublicRow 0 1 ∅) :=
  ⟨update.1.map (fun p => (separate 0 0 ∅ p).1),
    fun h => update.2 (h.map (fun q => (separate 0 1 ∅).symm (q, 0)))⟩

end Example

end SHIGURE.Reconstruction.RepairRule
