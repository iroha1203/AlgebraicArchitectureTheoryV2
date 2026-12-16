import Formal.SHIGURE.Part4.Ariadne.LocalRepairRestrict

/-! # Identity and composition for local repair objects in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W : Closed K} {H : Frame K R} {L : Layout K}

namespace LocalRepair

/-- Equality of retained operations determines the full padded repair. -/
theorem ext_inside {A B : LocalRepair H P U}
    (h : ∀ e : U.edges, A.op e.val = B.op e.val) : A = B := by
  apply LocalRepair.ext
  funext e
  by_cases he : e ∈ U.edges
  · exact h ⟨e, he⟩
  · exact (A.outside e he).trans (B.outside e he).symm

/-- Identity restriction preserves even the padded components. -/
theorem restrict_refl (A : LocalRepair H P U) :
    A.restrict (Closed.Sub.refl U) = A :=
  ext_inside (A.restrict_op _)

/-- On nested pieces, direct and iterated physical restrictions agree. -/
theorem restrict_trans {Z : Closed K} (A : LocalRepair H P Z) (i : U.Sub W) (k : W.Sub Z) :
    (A.restrict k).restrict i = A.restrict (i.trans k) := by
  apply ext_inside
  intro e
  exact ((A.restrict k).restrict_op i e).trans
    ((A.restrict_op k ⟨e.val, i.2.1 e.property⟩).trans (A.restrict_op (i.trans k) e).symm)

/-- The two local objects induced by one ambient repair agree on the overlap. -/
theorem restrict_ofGlobal (A : Repair H L Set.univ) (i : U.Sub W) :
    (ofGlobal A W).restrict i = ofGlobal A U := by
  apply ext_inside
  intro e
  exact ((ofGlobal A W).restrict_op i e).trans
    ((ofGlobal_op A W ⟨e.val, i.2.1 e.property⟩).trans (ofGlobal_op A U e).symm)

end LocalRepair
end SHIGURE.Ariadne
