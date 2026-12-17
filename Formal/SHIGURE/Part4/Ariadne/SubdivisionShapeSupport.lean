import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeWord
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeProject
import Formal.SHIGURE.Part4.Ariadne.PinShapeSupport

/-! # Support of subdivided paths and rewrite scripts in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

/-- Both segments of the substituted word project to the same old
name. Thus any set of old edges tests the word by a single membership. -/
theorem along_word (U : Set (Edge V)) (b : Edge V) :
    Along (project e ⁻¹' U) ((insert e).edge b) ↔ b ∈ U := by
  change Along (project e ⁻¹' U) (word e b) ↔ b ∈ U
  by_cases h : b = e
  · subst b
    rw [word_self]
    exact ⟨fun hp => hp.2, fun he => ⟨⟨trivial, he⟩, he⟩⟩
  · rw [show word e b = _ from word_other e ⟨b, h⟩]
    exact ⟨fun hp => hp.2, fun hb => ⟨trivial, hb⟩⟩

/-- Theorem 11.12. Substituting every occurrence of the chosen edge
preserves and reflects path support, even for repeated occurrences. -/
theorem along_iff {x y : V} (U : Set (Edge V)) (p : Path x y) :
    Along (project e ⁻¹' U) ((insert e).path p) ↔ Along U p := by
  induction p with
  | nil => exact Iff.rfl
  | @cons y z p a ih =>
    rw [Substitute.path_cons, along_comp]
    exact and_congr ih (along_word e U ⟨y, z, a⟩)

/-- Theorem 11.12. Each old script retains its face names and the
support of both contexts in either orientation of every rewrite. -/
theorem during_iff {x y : V} {a b : Path x y} (U : Set (Edge V)) (F : Set K.F)
    (l : Script K.toFaces a b) :
    During (project e ⁻¹' U) (Sum.inl '' F) ((insert e).script K (extra e) l) ↔
      During U F l := by
  induction l with
  | nil => exact Iff.rfl
  | cons l d ih =>
    change Step K.toFaces _ _ at d
    refine and_congr ih ?_
    change Step.inside (D := (insert e).faces K (extra e)) (project e ⁻¹' U) (Sum.inl '' F)
      ((insert e).step K (extra e) d) ↔ Step.inside U F d
    cases d with
    | positive f p q =>
      rw [Substitute.step_positive, Substitute.inside_reindex]
      exact and_congr Sum.inl_injective.mem_set_image
        (and_congr (along_iff e U p) (along_iff e U q))
    | negative f p q =>
      rw [Substitute.step_negative, Substitute.inside_reindex]
      exact and_congr Sum.inl_injective.mem_set_image
        (and_congr (along_iff e U p) (along_iff e U q))

end SHIGURE.Ariadne.Subdivision
