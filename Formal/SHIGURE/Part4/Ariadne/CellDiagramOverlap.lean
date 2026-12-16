import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed
import Formal.SHIGURE.Part4.Ariadne.CellDiagramLemmas

/-! # The common closed region in Construction 11.2 -/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

namespace Closed
variable {K : Cells V} (U W : Closed K)

/-- Retain just those cells shared by the two regions. -/
def inter : Closed K where
  vertices := U.vertices ∩ W.vertices
  edges := U.edges ∩ W.edges
  faces := U.faces ∩ W.faces
  triples := U.triples ∩ W.triples
  edge e h := by
    obtain ⟨x, y⟩ := U.edge e h.1
    obtain ⟨x', y'⟩ := W.edge e h.2
    exact ⟨⟨x, x'⟩, y, y'⟩
  face f h := by
    obtain ⟨x, y, l, r⟩ := U.face f h.1
    obtain ⟨x', y', l', r'⟩ := W.face f h.2
    exact ⟨⟨x, x'⟩, ⟨y, y'⟩, (along_inter _ _ _).mpr ⟨l, l'⟩,
      (along_inter _ _ _).mpr ⟨r, r'⟩⟩
  triple g h := by
    obtain ⟨x, y, l, r, a, b⟩ := U.triple g h.1
    obtain ⟨x', y', l', r', a', b'⟩ := W.triple g h.2
    exact ⟨⟨x, x'⟩, ⟨y, y'⟩, (along_inter _ _ _).mpr ⟨l, l'⟩,
      (along_inter _ _ _).mpr ⟨r, r'⟩, (during_inter _ _ _ _ _).mpr ⟨a, a'⟩,
      (during_inter _ _ _ _ _).mpr ⟨b, b'⟩⟩

/-- Projection of the overlap into the first region. -/
theorem inter_left : (U.inter W).Sub U :=
  ⟨Set.inter_subset_left, Set.inter_subset_left, Set.inter_subset_left, Set.inter_subset_left⟩

/-- Projection of the overlap into the second region. -/
theorem inter_right : (U.inter W).Sub W :=
  ⟨Set.inter_subset_right, Set.inter_subset_right, Set.inter_subset_right, Set.inter_subset_right⟩

/-- The intersection contains every region common to both pieces. -/
theorem sub_inter (R : Closed K) : R.Sub (U.inter W) ↔ R.Sub U ∧ R.Sub W := by
  simp only [Sub, inter, Set.subset_inter_iff, and_assoc, and_left_comm, and_comm]

end Closed
end SHIGURE.Ariadne
