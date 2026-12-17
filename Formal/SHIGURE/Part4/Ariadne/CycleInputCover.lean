import Formal.SHIGURE.Part4.Ariadne.CycleInputData
import Formal.SHIGURE.Part4.Ariadne.CellDiagramOverlap

/-! # The two one-edge regions of Example 11.16

## Implementation notes

Each region keeps the original vertex names in `cells`. Using separate
copies of the endpoints would require extra identifications to restrict
both local reidentifications to the same pair of vertices.
-/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip

/-- The outward region at `false` and the return region at `true`. -/
def part (i : Bool) : Closed cells where
  vertices := Set.univ
  edges := {if i then f else e}
  faces := ∅
  triples := ∅
  edge _ _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  face _ h := False.elim h
  triple _ h := False.elim h

/-- The regions cover every generator of the cycle in Example 11.16. -/
theorem cover : Closed.Covers part where
  vertices x := ⟨false, Set.mem_univ x⟩
  edges d := by
    rcases RoundTrip.edges d with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  faces z := Empty.elim z
  triples z := Empty.elim z

/-- Both vertex coordinates survive restriction to the overlap. -/
theorem overlap_vertices :
    ((part false).inter (part true)).vertices = Set.univ :=
  Set.inter_self Set.univ

/-- The overlap carries no edge equation relating the two coordinates. -/
theorem overlap_edges :
    ((part false).inter (part true)).edges = ∅ := by
  apply Set.ext
  intro d
  change (d = e ∧ d = f) ↔ False
  refine ⟨?_, False.elim⟩
  rintro ⟨he, hf⟩
  have h : Vertex.s = Vertex.t :=
    congrArg (fun a : Edge Vertex => a.1) (he.symm.trans hf)
  cases h

end SHIGURE.Ariadne.RoundTrip
