import Formal.SHIGURE.Part4.Ariadne.PathScopeData
import Formal.SHIGURE.Part4.Ariadne.CellDiagramOverlap

/-! # The two closed regions of Example 11.15

## Implementation notes

The regions retain the original edge names even when a repair scope forbids
both edges. Deleting a forbidden edge would lose its constraint on the
reidentification at the shared vertex.
-/

namespace SHIGURE.Ariadne.TwoStep

/-- The left region (`false`) and the right region (`true`) each retain
one edge of the path and both of its endpoints. -/
def part (i : Bool) : Closed cells where
  vertices := if i then {Vertex.w, Vertex.q} else {Vertex.p, Vertex.w}
  edges := {if i then e2 else e1}
  faces := ∅
  triples := ∅
  edge d hd := by
    change d = (if i then e2 else e1) at hd
    subst d
    cases i <;> exact ⟨Or.inl rfl, Or.inr rfl⟩
  face f _ := Empty.elim f
  triple g _ := Empty.elim g

/-- The regions in Example 11.15 give a closed cover for strict descent. -/
theorem cover : Closed.Covers part where
  vertices v := by
    cases v
    · exact ⟨false, Or.inl rfl⟩
    · exact ⟨false, Or.inr rfl⟩
    · exact ⟨true, Or.inr rfl⟩
  edges d := by
    rcases TwoStep.edges d with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  faces f := Empty.elim f
  triples g := Empty.elim g

/-- Only the free middle vertex of Example 11.15 admits shared vertex data. -/
theorem overlap_vertices :
    ((part false).inter (part true)).vertices = {Vertex.w} := by
  ext v
  cases v <;> simp [Closed.inter, part]

/-- The overlap in Example 11.15 imposes no edge constraint of its own. -/
theorem overlap_edges :
    ((part false).inter (part true)).edges = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro d hd
  change d = e1 ∧ d = e2 at hd
  have h : Vertex.p = Vertex.w := congrArg (fun e : Edge Vertex => e.1) (hd.1.symm.trans hd.2)
  cases h

end SHIGURE.Ariadne.TwoStep
