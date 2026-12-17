import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicProjection
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearCollapse

/-! # The local vector spaces of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
open Partition
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (H : Frame K R) (hf : L.P.Fixed H)

/-- The additional local component uses the linear structure
induced at the new vertex by the first kernel isomorphism. -/
def supplement : Submodule k F.Mid where
  carrier := {a | e ∉ U.edges → a = 0}
  add_mem' := (F.parameter U).add_mem
  zero_mem' := (F.parameter U).zero_mem
  smul_mem' := by
    intro r a ha he
    rw [ha he, smul_zero]

/-- The relative face identification is linear in the actual
local spaces of Theorem 11.7. -/
def localFaceLine :
    Space.C2 k (layout e L).P (part e U) F.selection ≃ₗ[k] Space.C2 k L.P U R :=
  { F.localFaces L U with map_smul' := fun _ _ => rfl }

/-- Scalar multiplication commutes with zero extension since
each retained edge uses its original vertex module. -/
theorem pad_smul (a : Space.C1 k (layout e L).P (part e U) F.selection) (r : k) :
    Piece.extend _ (part e U).edges (r • a).val = r • Piece.extend _ (part e U).edges a.val := by
  funext d
  rw [Pi.smul_apply]
  by_cases hd : d ∈ (part e U).edges
  · rw [Piece.extend_mem _ _ hd, Piece.extend_mem _ _ hd]
    rfl
  · rw [Piece.extend_out _ _ hd, Piece.extend_out _ _ hd, smul_zero]

include lin in
/-- Linearize both components of the actual local coordinate
change, retaining exactly one parameter on the chosen piece. -/
def localEdgeLine :
    Space.C1 k (layout e L).P (part e U) F.selection ≃ₗ[k] Space.C1 k L.P U R × F.supplement k U :=
  { F.localEdges L h U with
    map_smul' := by
      intro r a
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change U.cut1 R (F.collapse (Piece.extend _ (part e U).edges (r • a).val)) = _
        rw [F.pad_smul, F.collapse_smul k lin]
        rfl
      · change Piece.extend _ (part e U).edges (r • a).val (first e) = _
        rw [F.pad_smul]
        rfl }

end Factor

end SHIGURE.Ariadne.Subdivision
