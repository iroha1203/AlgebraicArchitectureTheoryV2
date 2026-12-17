import Formal.SHIGURE.Part4.Ariadne.PinShapeNames
import Formal.SHIGURE.Part4.Ariadne.PinShapeSupport

/-! # Embedding a closed part in the point environment -/

namespace SHIGURE.Ariadne.Pin
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)

/-- The image of a region contains its original occurrences
and all of its rewritten contexts, with no fresh edges or faces. -/
def part (U : Closed K) : Closed (shape D) where
  vertices := {x | x.val ∈ U.vertices}
  edges := old D '' U.edges
  faces := Sum.inl '' U.faces
  triples := U.triples
  edge := by
    rintro _ ⟨e, he, rfl⟩
    exact U.edge e he
  face := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨s, t, p, q⟩ := U.face f hf
    have h : ∀ e ∈ U.edges, Along (old D '' U.edges) ((embed D).edge e) :=
      fun e he => ⟨trivial, e, he, rfl⟩
    exact ⟨s, t, (embed D).along h p, (embed D).along h q⟩
  triple := by
    intro g hg
    obtain ⟨s, t, p, q, a, b⟩ := U.triple g hg
    have h : ∀ e ∈ U.edges, Along (old D '' U.edges) ((embed D).edge e) :=
      fun e he => ⟨trivial, e, he, rfl⟩
    exact ⟨s, t, (embed D).along h p, (embed D).along h q,
      (embed D).during K (extra D) U.faces h a, (embed D).during K (extra D) U.faces h b⟩

/-- The original part includes a vertex exactly when its image does. -/
theorem vertex_part (U : Closed K) (x : V) :
    (⟨x⟩ : Node D) ∈ (part D U).vertices ↔ x ∈ U.vertices := Iff.rfl

/-- Old edge membership is preserved and reflected. -/
theorem edge_part (U : Closed K) (e : Edge V) :
    old D e ∈ (part D U).edges ↔ e ∈ U.edges :=
  (old_injective D).mem_set_image

/-- A new edge never belongs to the image, even for the whole region. -/
theorem copy_outside (U : Closed K) (e : Free D) : copy D e ∉ (part D U).edges := by
  rintro ⟨a, _, h⟩
  exact old_ne_copy D a e h

end SHIGURE.Ariadne.Pin
