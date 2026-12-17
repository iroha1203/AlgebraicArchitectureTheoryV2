import Formal.SHIGURE.Part4.Ariadne.PartitionRegion
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Intermediate regions at one level of Theorem 11.7, stage 4

The map `σ` assigns each original piece to a node. Fibers partition the
indices even when pieces coincide, and a node may have no leaves.
-/

namespace SHIGURE.Ariadne.Level
open Quiver Partition
universe u v s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {J : Type*} {I : Type*} {P : Type*} (U : J → Closed K) (σ : J → I)

/-- Each leaf in stage 4 of Theorem 11.7 contributes all four degrees
to the `region` at its assigned node. -/
private theorem leaf_sub (x : J) : (U x).Sub (region U {y | σ y = σ x}) :=
  Closed.sub_union (fun y : {y : J // σ y = σ x} => U y.val) ⟨x, rfl⟩

/-- The original cover in Theorem 11.7 supplies a covering node for
each cell at any stage 4 level, including isolated vertices. -/
theorem covers (h : Closed.Covers U) :
    Closed.Covers (fun i => region U {x | σ x = i}) := by
  constructor
  · intro v
    obtain ⟨x, hx⟩ := h.vertices v
    exact ⟨σ x, (leaf_sub U σ x).1 hx⟩
  · intro e
    obtain ⟨x, hx⟩ := h.edges e
    exact ⟨σ x, (leaf_sub U σ x).2.1 hx⟩
  · intro f
    obtain ⟨x, hx⟩ := h.faces f
    exact ⟨σ x, (leaf_sub U σ x).2.2.1 hx⟩
  · intro g
    obtain ⟨x, hx⟩ := h.triples g
    exact ⟨σ x, (leaf_sub U σ x).2.2.2 hx⟩

/-- For the sharing test in Theorem 11.7, stage 4, an occurrence at
a distinct node supplies an `external` occurrence even on overlaps. -/
theorem outside (i j : I) (h : j ≠ i) :
    (region U {x | σ x = j}).edges ⊆ external U {x | σ x = i} := by
  intro e he
  obtain ⟨x, hx, hex⟩ := (mem_region_edges_iff U {x | σ x = j} e).mp he
  change σ x = j at hx
  exact (mem_external_iff U {x | σ x = i} e).mpr ⟨x, fun hi => h (hx.symm.trans hi), hex⟩

/-- For a parent map in Theorem 11.7, stage 4, assembling the immediate
children yields the same closed region as grouping the leaves directly. -/
theorem join (r : I → P) (p : P) :
    Closed.union (fun i : {i : I // r i = p} => region U {x | σ x = i.val}) =
      region U {x | (r ∘ σ) x = p} := by
  let children := fun i : {i : I // r i = p} => region U {x | σ x = i.val}
  let leaves := fun x : {x : J // (r ∘ σ) x = p} => U x.val
  have forward : (Closed.union children).Sub (Closed.union leaves) := by
    apply (Closed.union_sub children _).mpr
    intro i
    change (region U {x | σ x = i.val}).Sub (region U {x | (r ∘ σ) x = p})
    apply region_sub U
    intro x hx
    change σ x = i.val at hx
    exact (congrArg r hx).trans i.property
  have backward : (Closed.union leaves).Sub (Closed.union children) := by
    apply (Closed.union_sub leaves _).mpr
    intro x
    exact (leaf_sub U σ x.val).trans (Closed.sub_union children ⟨σ x.val, x.property⟩)
  exact Closed.ext (Set.Subset.antisymm forward.1 backward.1)
    (Set.Subset.antisymm forward.2.1 backward.2.1)
    (Set.Subset.antisymm forward.2.2.1 backward.2.2.1)
    (Set.Subset.antisymm forward.2.2.2 backward.2.2.2)

end SHIGURE.Ariadne.Level
