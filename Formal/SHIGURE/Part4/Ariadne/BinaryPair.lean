import Formal.SHIGURE.Part4.Ariadne.BinaryData
import Formal.SHIGURE.Part4.Ariadne.PatchGluing

/-! # Gluing a strict pair of repairs in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Binary
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}

/-- The object gluing step of (11.6) after strictification. On the given closed
cover, equality in one order suffices because both orders retain the same edges. -/
theorem glue_pair (L : Layout K) (U W : Closed K) (c : Closed.Covers (Mayer.pieces U W))
    (A : LocalRepair H L.P U) (B : LocalRepair H L.P W)
    (h : A.restrict (U.inter_left W) = B.restrict (U.inter_right W)) :
    ∃! D : Repair H L Set.univ, LocalRepair.ofGlobal D U = A ∧ LocalRepair.ofGlobal D W = B := by
  have edge (e : (U.inter W).edges) : A.op e.val = B.op e.val := by
    rw [← A.restrict_op (U.inter_left W) e, h, B.restrict_op (U.inter_right W) e]
  have rev : B.restrict (W.inter_left U) = A.restrict (W.inter_right U) := by
    apply LocalRepair.ext_inside
    intro e
    rw [B.restrict_op _ e, A.restrict_op _ e]
    exact (edge ⟨e.val, e.property.2, e.property.1⟩).symm
  let F : ∀ b : Bool, LocalRepair H L.P (Mayer.pieces U W b)
    | false => B
    | true => A
  have compat (i j : Bool) :
      (F i).restrict ((Mayer.pieces U W i).inter_left (Mayer.pieces U W j)) =
      (F j).restrict ((Mayer.pieces U W i).inter_right (Mayer.pieces U W j)) := by
    cases i <;> cases j
    · rfl
    · exact rev
    · exact h
    · rfl
  obtain ⟨D, hD, hu⟩ := Patch.glue_repairs L (Mayer.pieces U W) c F compat
  refine ⟨D, ⟨hD true, hD false⟩, fun T hT => hu T ?_⟩
  intro b
  cases b
  · exact hT.2
  · exact hT.1

end SHIGURE.Ariadne.Binary
