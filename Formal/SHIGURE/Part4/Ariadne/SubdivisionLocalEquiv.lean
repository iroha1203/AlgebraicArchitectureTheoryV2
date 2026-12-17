import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalPadding

/-! # All corrections of a closed piece in Theorem 11.12 -/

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

/-- Expanding with the observed segment value restores both the
originally retained edges and the internal segment labels. -/
theorem unfold_fold (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) :
    F.unfoldLocal L h U (F.foldLocal L h U a) (F.firstLocal L U a) = a := by
  apply Subtype.ext
  rw [← cut_extend _ (F.unfoldLocal L h U _ _).val, F.extend_unfold, F.extend_fold]
  change (part e U).cut1 F.selection
    (F.expand (F.collapse (extend _ (part e U).edges a.val))
      (extend _ (part e U).edges a.val (first e))) = a.val
  rw [F.expand_collapse]
  exact cut_extend _ _

/-- Every admissible parameter and local correction are recovered. -/
theorem fold_unfold (a : LocalKernel.C1 L.P U R) (b : F.parameter U) :
    (F.foldLocal L h U (F.unfoldLocal L h U a b), F.firstLocal L U (F.unfoldLocal L h U a b)) =
      (a,b) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change U.cut1 R (F.collapse (extend _ (part e U).edges
      (F.unfoldLocal L h U a b).val)) = a.val
    rw [F.extend_unfold, F.collapse_expand]
    exact cut_extend _ _
  · change extend _ (part e U).edges (F.unfoldLocal L h U a b).val (first e) = b.val
    rw [F.extend_unfold, F.expand_first]

/-- Theorem 11.12 on arbitrary pieces, with the new factor present
exactly on the pieces containing the subdivided edge. -/
def localEdges : LocalKernel.C1 (layout e L).P (part e U) F.selection ≃+
    LocalKernel.C1 L.P U R × F.parameter U where
  toFun a := (F.foldLocal L h U a, F.firstLocal L U a)
  invFun p := F.unfoldLocal L h U p.1 p.2
  left_inv := F.unfold_fold L h U
  right_inv p := F.fold_unfold L h U p.1 p.2
  map_add' a b := by
    have he : extend _ (part e U).edges (a + b).val =
        extend _ (part e U).edges a.val + extend _ (part e U).edges b.val :=
      map_add _ a.val b.val
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change U.cut1 R (F.collapse (extend _ (part e U).edges (a + b).val)) = _
      rw [he, map_add, map_add]
      rfl
    · change extend _ (part e U).edges (a + b).val (first e) = _
      rw [he]
      rfl

/-- On a region containing the edge, the first restored segment
carries exactly the specified additional coordinate. -/
theorem unfold_first (a : LocalKernel.C1 L.P U R) (b : F.parameter U) (he : e ∈ U.edges) :
    (F.unfoldLocal L h U a b).val ⟨first e, he⟩ = b.val := rfl

/-- The second restored segment compensates the transported label. -/
theorem unfold_second (a : LocalKernel.C1 L.P U R) (b : F.parameter U) (he : e ∈ U.edges) :
    (F.unfoldLocal L h U a b).val ⟨second e, he⟩ =
      a.val ⟨e, he⟩ - F.rhoRight b.val :=
  congrArg (· - F.rhoRight b.val) (extend_mem _ a.val he)

end Factor

end SHIGURE.Ariadne.Subdivision
