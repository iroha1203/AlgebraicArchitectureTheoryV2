import Formal.SHIGURE.Part4.Ariadne.PartitionData
import Formal.SHIGURE.Part4.Ariadne.CellDiagramOverlap
import Formal.SHIGURE.Part4.Ariadne.CellDiagramUnion

/-! # Edge visibility during assembly in Theorem 11.7

## Implementation notes

The tests in stages 1 and 4 use only the closed pieces indexed by the
cover. They work for arbitrary families, including empty subfamilies.
Taking the complement of the indices preserves occurrences of a shared
edge on both sides. Complementing the set of edge names would lose them.
-/

namespace SHIGURE.Ariadne.Partition
open Quiver
universe u v w s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {J : Type w} (U : J → Closed K) (A : Set J)

/-- The intermediate region of stage 4 retains the cells of its children
with their original names via the closed union of Construction 11.2. -/
def region : Closed K := Closed.union (fun i : A => U i.val)

/-- The outside occurrences used by `publicEdges` in stage 4. Restricting
to an edge of `region U A` gives the sharing test. -/
def external : Set (Edge V) := (region U Aᶜ).edges

/-- Read an edge of the stage 4 union by exhibiting an original member. -/
theorem mem_region_edges_iff (e : Edge V) :
    e ∈ (region U A).edges ↔ ∃ i ∈ A, e ∈ (U i).edges := by
  change e ∈ (⋃ i : A, (U i.val).edges) ↔ _
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨i, h⟩ => ⟨i.val, i.property, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

/-- An outside witness for stage 4 is an occurrence at an omitted index. -/
theorem mem_external_iff (e : Edge V) :
    e ∈ external U A ↔ ∃ j ∉ A, e ∈ (U j).edges :=
  mem_region_edges_iff U Aᶜ e

/-- The overlap in stage 4 requires occurrences on both sides of the
chosen set of indices, even if two pieces coincide. -/
theorem mem_shared_iff (e : Edge V) :
    e ∈ ((region U A).inter (region U Aᶜ)).edges ↔
      (∃ i ∈ A, e ∈ (U i).edges) ∧ (∃ j ∉ A, e ∈ (U j).edges) :=
  and_congr (mem_region_edges_iff U A e) (mem_external_iff U A e)

/-- The outside test for one member in stage 1 excludes its own index. -/
theorem mem_external_singleton_iff (i : J) (e : Edge V) :
    e ∈ external U {i} ↔ ∃ j ≠ i, e ∈ (U j).edges :=
  mem_external_iff U {i} e

/-- For an edge of the given member, the stage 1 union of pairwise
overlaps `Wᵢ` detects exactly the outside occurrences. -/
theorem mem_overlap_iff (i : J) (e : Edge V) (he : e ∈ (U i).edges) :
    e ∈ (Closed.union (fun j : {j : J // j ≠ i} => (U i).inter (U j.val))).edges ↔
      e ∈ external U {i} := by
  change e ∈ (⋃ j : {j : J // j ≠ i}, ((U i).inter (U j.val)).edges) ↔ _
  rw [Set.mem_iUnion, mem_external_singleton_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j.val, j.property, hj.2⟩
  · rintro ⟨j, hji, hj⟩
    exact ⟨⟨j, hji⟩, he, hj⟩

variable {A} {B : Set J}

/-- A child of an assembly in stage 4 includes into its parent in all
four degrees, so the same names index the restricted cochains. -/
theorem region_sub (h : A ⊆ B) : (region U A).Sub (region U B) := by
  apply (Closed.union_sub (fun i : A => U i.val) (region U B)).mpr
  intro i
  exact Closed.sub_union (fun j : B => U j.val) ⟨i.val, h i.property⟩

variable (L : Layout K) {e : Edge V}

/-- In stage 4 a shared always allowed edge is public in the child.
Once no outside member sees it, the parent retains it internally. -/
theorem public_then_internal (h : A ⊆ B) (ha : e ∈ L.always)
    (hs : e ∈ ((region U A).inter (region U Aᶜ)).edges)
    (ho : e ∉ external U B) :
    e ∈ publicEdges L (external U A) ∧
      e ∈ (region U B).edges ∩ internalEdges L (external U B) :=
  ⟨.inr ⟨ha, hs.2⟩, (region_sub U h).2.1 hs.1, ha, ho⟩

/-- Every candidate in a child remains available for the permission
test in stage 4, regardless of sharing at either stage. -/
theorem candidate_stays_public (h : A ⊆ B) (he : e ∈ (region U A).edges)
    (hc : e ∈ L.candidates) :
    e ∈ publicEdges L (external U A) ∧
      e ∈ (region U B).edges ∩ publicEdges L (external U B) :=
  ⟨.inl hc, (region_sub U h).2.1 he, .inl hc⟩

end SHIGURE.Ariadne.Partition
