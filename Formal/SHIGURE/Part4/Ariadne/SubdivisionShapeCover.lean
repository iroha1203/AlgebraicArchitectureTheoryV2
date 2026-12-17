import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeLayout
import Formal.SHIGURE.Part4.Ariadne.PartitionRegion

/-! # Covers and private occurrences in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

variable {J : Type*} (U : J → Closed K)

/-- Closed pieces still cover the presentation. The new vertex
occurs in precisely the pieces covering the chosen old edge. -/
theorem covers (h : Closed.Covers U) : Closed.Covers (fun j => part e (U j)) where
  vertices := by
    rintro (x | _)
    · exact h.vertices x
    · exact h.edges e
  edges a := h.edges (project e a)
  faces := by
    rintro (f | f)
    · obtain ⟨j,hj⟩ := h.faces f
      exact ⟨j, f, hj, rfl⟩
    · exact Empty.elim f
  triples := h.triples

/-- Every outside occurrence corresponds to an outside occurrence of
the projected name, including for unions in the elimination order. -/
theorem external_eq (A : Set J) :
    Partition.external (fun j => part e (U j)) A = project e ⁻¹' Partition.external U A := by
  ext a
  rw [Partition.mem_external_iff, Set.mem_preimage, Partition.mem_external_iff]
  rfl

/-- Both segments remain internal whenever the chosen edge does. -/
theorem internal (A : Set J) (h : e ∉ Partition.external U A) :
    first e ∉ Partition.external (fun j => part e (U j)) A ∧
    second e ∉ Partition.external (fun j => part e (U j)) A := by
  rw [external_eq]
  exact ⟨h,h⟩

end SHIGURE.Ariadne.Subdivision
