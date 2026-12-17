import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeEdges
import Formal.SHIGURE.Part4.Ariadne.LocalRepairData

/-! # The local parameter in Theorem 11.12

## Implementation notes

Pad by zero as in Theorem 11.6 to distinguish a piece containing
the subdivided edge from a piece containing only its endpoints.
The parameter subgroup has no extra choice in the latter piece.
 -/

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
open Piece
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (U : Closed K)

/-- The first label, forced to vanish off the piece. -/
def parameter : AddSubgroup F.Mid where
  carrier := {a | e ∉ U.edges → a = 0}
  add_mem' := by
    intro a b ha hb ht
    rw [ha ht, hb ht, add_zero]
  zero_mem' := fun _ => rfl
  neg_mem' := by
    intro a ha ht
    rw [ha ht, neg_zero]

/-- A piece containing the chosen edge has the whole new kernel. -/
theorem parameter_full (he : e ∈ U.edges) : F.parameter U = ⊤ := by
  ext a
  exact iff_of_true (fun h => (h he).elim) trivial

/-- On all other pieces no new coordinate survives. -/
theorem parameter_zero (he : e ∉ U.edges) : F.parameter U = ⊥ := by
  ext a
  exact ⟨fun ha => ha he, fun ha _ => ha⟩

/-- Read the first segment in the zero extension. -/
def firstLocal (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) : F.parameter U :=
  ⟨extend _ (part e U).edges a.val (first e),
    fun he => extend_out _ a.val (i := first e) he⟩

include h in
/-- Restrict the ambient contraction to relative local cochains. -/
def foldLocal (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) : LocalKernel.C1 L.P U R :=
  LocalKernel.cut1 L.P U R
    ⟨F.collapse (extend _ (part e U).edges a.val),
      (F.fixed_edges L h _).mp (inflate _ (layout e L).P.edges (part e U).edges a).property⟩

include h in
/-- Expand an old relative cochain with an admissible first label. -/
def unfoldLocal (a : LocalKernel.C1 L.P U R) (b : F.parameter U) :
    LocalKernel.C1 (layout e L).P (part e U) F.selection :=
  LocalKernel.cut1 (layout e L).P (part e U) F.selection
    ⟨F.expand (extend _ U.edges a.val) b.val, (F.fixed_edges L h _).mpr (by
      rw [F.collapse_expand]
      exact (inflate _ L.P.edges U.edges a).property)⟩

end Factor

end SHIGURE.Ariadne.Subdivision
