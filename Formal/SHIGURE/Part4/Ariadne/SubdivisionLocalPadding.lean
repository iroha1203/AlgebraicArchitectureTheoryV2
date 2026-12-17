import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalData

/-! # Commuting zero extensions of the local parameters in Theorem 11.12 -/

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

/-- Padding a contracted local correction gives exactly the
contraction of the padded correction, also outside the piece. -/
theorem extend_fold (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) :
    extend _ U.edges (F.foldLocal L h U a).val =
      F.collapse (extend _ (part e U).edges a.val) := by
  funext b
  by_cases hb : b ∈ U.edges
  · exact extend_mem _ _ hb
  rw [extend_out _ _ hb]
  by_cases be : b = e
  · subst b
    rw [F.collapse_pair, extend_out _ _ (i := first e) hb,
      extend_out _ _ (i := second e) hb, map_zero, add_zero]
  · exact ((F.collapse_keep _ ⟨b, be⟩).trans (extend_out _ _ (i := keep e ⟨b, be⟩) hb)).symm

/-- The free parameter has precisely the support needed for
expansion to commute with padding both segments by zero. -/
theorem extend_unfold (a : LocalKernel.C1 L.P U R) (b : F.parameter U) :
    extend _ (part e U).edges (F.unfoldLocal L h U a b).val =
      F.expand (extend _ U.edges a.val) b.val := by
  funext d
  by_cases hd : d ∈ (part e U).edges
  · exact extend_mem _ _ hd
  rw [extend_out _ _ hd]
  rcases cases_edge e d with ⟨c,rfl⟩ | rfl | rfl
  · exact (extend_out _ a.val (i := c.val) hd).symm
  · exact (b.property hd).symm
  · rw [F.expand_second, extend_out _ _ (i := e) hd, b.property hd, map_zero, sub_zero]

end Factor

end SHIGURE.Ariadne.Subdivision
