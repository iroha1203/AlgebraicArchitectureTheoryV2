import Formal.SHIGURE.Part4.Ariadne.ParallelInputLayout
import Formal.SHIGURE.Part4.Ariadne.MayerData

/-! # The two single-face regions of Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

/-- A region retains the common edge and exactly the indicated fixed side. -/
def region (i : Bool) : Closed cells where
  vertices := Set.univ
  edges := {e,side i}
  faces := {i}
  triples := ∅
  edge _ _ := ⟨trivial,trivial⟩
  face := by
    intro j hj
    change j = i at hj
    subst j
    exact ⟨trivial,trivial,⟨trivial,Or.inl rfl⟩,trivial,Or.inr rfl⟩
  triple _ h := h.elim

/-- The cover in the indexing convention of Theorem 11.6. -/
theorem cover : Closed.Covers (Mayer.pieces (region false) (region true)) where
  vertices _ := ⟨true,trivial⟩
  edges d := by
    rcases ParallelEdges.edges d with rfl | ⟨i,rfl⟩
    · exact ⟨true,Or.inl rfl⟩
    cases i
    · exact ⟨true,Or.inr rfl⟩
    · exact ⟨false,Or.inr rfl⟩
  faces i := by
    change Bool at i
    cases i
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  triples i := i.elim

/-- The actual overlap carries only the common edge. -/
abbrev overlap := (region false).inter (region true)

/-- Both fixed vertices are retained. -/
theorem overlap_vertices : overlap.vertices = Set.univ := Set.inter_self _

/-- Neither fixed edge lies in the intersection. -/
theorem overlap_edges : overlap.edges = {e} := by
  ext d
  change (d = e ∨ d = side false) ∧ (d = e ∨ d = side true) ↔ d = e
  constructor
  · rintro ⟨h|h,k|k⟩
    · exact h
    · exact h
    · exact k
    · cases side_injective (h.symm.trans k)
  · exact fun h => ⟨.inl h,.inl h⟩

/-- No face equation remains on the overlap. -/
theorem overlap_faces : overlap.faces = ∅ := by
  ext i
  change i = false ∧ i = true ↔ False
  exact ⟨fun ⟨h,k⟩ => Bool.false_ne_true (h.symm.trans k), False.elim⟩

end SHIGURE.Ariadne.ParallelEdges
