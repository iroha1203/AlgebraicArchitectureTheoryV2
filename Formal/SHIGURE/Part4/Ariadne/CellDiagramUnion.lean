import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed
import Formal.SHIGURE.Part4.Ariadne.CellDiagramLemmas
import Mathlib.Data.Set.Lattice

/-! # Unions of closed pieces in Construction 11.2

## Implementation notes

The index type may be empty or infinite. Use the same member for a cell
and all of its boundary data. A family need not cover the presentation
to have a union, as required for intermediate regions in Theorem 11.7.
-/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

namespace Closed
variable {K : Cells V} {I : Type w} (U : I → Closed K)

/-- The union of any family, retaining exactly the names occurring in it. -/
def union : Closed K where
  vertices := ⋃ i, (U i).vertices
  edges := ⋃ i, (U i).edges
  faces := ⋃ i, (U i).faces
  triples := ⋃ i, (U i).triples
  edge e h := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨x, y⟩ := (U i).edge e hi
    exact ⟨Set.mem_iUnion.mpr ⟨i, x⟩, Set.mem_iUnion.mpr ⟨i, y⟩⟩
  face f h := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨x, y, l, r⟩ := (U i).face f hi
    exact ⟨Set.mem_iUnion.mpr ⟨i, x⟩, Set.mem_iUnion.mpr ⟨i, y⟩,
      l.mono (Set.subset_iUnion (fun j => (U j).edges) i), r.mono (Set.subset_iUnion (fun j => (U j).edges) i)⟩
  triple g h := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨x, y, l, r, a, b⟩ := (U i).triple g hi
    exact ⟨Set.mem_iUnion.mpr ⟨i, x⟩, Set.mem_iUnion.mpr ⟨i, y⟩,
      l.mono (Set.subset_iUnion (fun j => (U j).edges) i), r.mono (Set.subset_iUnion (fun j => (U j).edges) i),
      a.mono (Set.subset_iUnion (fun j => (U j).edges) i) (Set.subset_iUnion (fun j => (U j).faces) i),
      b.mono (Set.subset_iUnion (fun j => (U j).edges) i) (Set.subset_iUnion (fun j => (U j).faces) i)⟩

/-- Every piece includes into the assembled region. -/
theorem sub_union (i : I) : (U i).Sub (union U) :=
  ⟨Set.subset_iUnion (fun j => (U j).vertices) i, Set.subset_iUnion (fun j => (U j).edges) i,
   Set.subset_iUnion (fun j => (U j).faces) i, Set.subset_iUnion (fun j => (U j).triples) i⟩

/-- No further generators are forced when forming the union. -/
theorem union_sub (W : Closed K) : (union U).Sub W ↔ ∀ i, (U i).Sub W := by
  constructor
  · intro h i
    obtain ⟨v, e, f, g⟩ := sub_union U i
    exact ⟨v.trans h.1, e.trans h.2.1, f.trans h.2.2.1, g.trans h.2.2.2⟩
  · intro h
    exact ⟨Set.iUnion_subset fun i => (h i).1, Set.iUnion_subset fun i => (h i).2.1,
      Set.iUnion_subset fun i => (h i).2.2.1, Set.iUnion_subset fun i => (h i).2.2.2⟩

end Closed
end SHIGURE.Ariadne
