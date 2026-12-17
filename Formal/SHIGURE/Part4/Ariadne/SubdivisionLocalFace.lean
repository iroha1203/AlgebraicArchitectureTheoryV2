import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordDifferential
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameData

/-! # Local face equations under subdivision in Theorem 11.12 -/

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

/-- The faces of `part e U` are exactly the old retained faces, with
the same signed defects. -/
private theorem cut_faces_equation (H : Frame K R) (c : R.C2 K) :
    (part e U).cut2 F.selection (F.faces K c) = -(part e U).delta (F.frame H) ↔
      U.cut2 R c = -U.delta H := by
  constructor
  · intro hc
    funext f
    have he := congrFun hc ⟨.inl f.val, f.val, f.property, rfl⟩
    change c f.val = -(F.frame H).delta (.inl f.val) at he
    rw [F.delta_eq] at he
    exact he
  · intro hc
    funext b
    rcases b with ⟨_, f, hf, rfl⟩
    change c f = -(F.frame H).delta (.inl f)
    rw [F.delta_eq]
    exact congrFun hc ⟨f, hf⟩

/-- Theorem 11.12. On every closed piece, `foldLocal` preserves
and reflects the face equation defining a local solution. -/
theorem fold_equation (H : Frame K R)
    (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) :
    (part e U).d1 F.selection a.val = -(part e U).delta (F.frame H) ↔
      U.d1 R (F.foldLocal L h U a).val = -U.delta H := by
  let b : F.selection.C1 := extend _ (part e U).edges a.val
  have hb : (part e U).cut1 F.selection b = a.val := cut_extend _ a.val
  have hd := (part e U).d1_cut F.selection b
  rw [hb, F.collapse_d1] at hd
  have hf : U.d1 R (F.foldLocal L h U a).val = U.cut2 R (R.d1 K (F.collapse b)) :=
    U.d1_cut R (F.collapse b)
  rw [hd, hf]
  exact F.cut_faces_equation U H _

end Factor

end SHIGURE.Ariadne.Subdivision
