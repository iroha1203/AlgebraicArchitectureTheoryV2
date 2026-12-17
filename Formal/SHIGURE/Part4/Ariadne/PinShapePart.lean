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

/-- The single-step inclusion of Proposition 11.10 preserves and
reflects path support, even for an arbitrary set of old edge names. -/
theorem along_embed_iff {x y : V} (U : Set (Edge V)) (p : Path x y) :
    Along (old D '' U) ((embed D).path p) ↔ Along U p := by
  induction p with
  | nil => exact Iff.rfl
  | @cons y z p e ih =>
    exact and_congr ih (show old D ⟨y, z, e⟩ ∈ old D '' U ↔ _ from (old_injective D).mem_set_image)

/-- Proposition 11.10. Testing a script on the images of two
arbitrary sets detects exactly its old faces and the edges of
both contexts. Neither orientation adds a support requirement. -/
theorem during_embed_iff {x y : V} {a b : Path x y} (U : Set (Edge V)) (F : Set K.F)
    (l : Script K.toFaces a b) :
    During (old D '' U) (Sum.inl '' F) ((embed D).script K (extra D) l) ↔ During U F l := by
  induction l with
  | nil => exact Iff.rfl
  | cons l e ih =>
    change Step K.toFaces _ _ at e
    refine and_congr ih ?_
    change Step.inside (D := (embed D).faces K (extra D)) (old D '' U) (Sum.inl '' F)
      ((embed D).step K (extra D) e) ↔ Step.inside U F e
    cases e with
    | positive f p q =>
      rw [Substitute.step_positive, Substitute.inside_reindex]
      exact and_congr (Sum.inl_injective.mem_set_image)
        (and_congr (along_embed_iff D U p) (along_embed_iff D U q))
    | negative f p q =>
      rw [Substitute.step_negative, Substitute.inside_reindex]
      exact and_congr (Sum.inl_injective.mem_set_image)
        (and_congr (along_embed_iff D U p) (along_embed_iff D U q))

end SHIGURE.Ariadne.Pin
