import Formal.SHIGURE.Part4.Ariadne.GapData

/-! # Prescribed reidentifications versus vertex equations in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Gap
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- Keep the actual vertex cochain as a witness for the comparison. -/
theorem arrow_iff (A B : LocalRepair H P U) :
    Nonempty (A ⟶ B) ↔ ∃ v, LocalKernel.d0 P U R v = between A B := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.vertex, ?_⟩
    unfold between
    rw [f.translate.target, add_sub_cancel_left]
    rfl
  · rintro ⟨v, h⟩
    refine ⟨(localReidentEquiv A B).symm ⟨v, ?_⟩⟩
    rw [h, between, add_comm, sub_add_cancel]

end SHIGURE.Ariadne.Gap
