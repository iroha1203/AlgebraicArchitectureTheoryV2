import Formal.SHIGURE.Part4.Ariadne.IntegrateData
import Formal.SHIGURE.Part4.Ariadne.BinaryEssential

/-! # Choosing compatible local repairs in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Integrate
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}

/-- For (11.7) both repairs may be chosen afresh. Any overlap arrow gives an
object of the homotopy pullback in (11.6), since local repairs form a groupoid. -/
theorem choose_iff (L : Layout K) (H : Frame K R) (U W : Closed K)
    (c : Closed.Covers (Mayer.pieces U W)) :
    (∃ (A : LocalRepair H L.P U) (B : LocalRepair H L.P W),
      Nonempty (A.restrict (U.inter_left W) ⟶ B.restrict (U.inter_right W))) ↔
      Nonempty (Repair H L Set.univ) := by
  constructor
  · rintro ⟨A, B, ⟨f⟩⟩
    let T : Binary.Overlap H L.P U W := ⟨A, B, asIso f⟩
    exact ⟨(Binary.equivalence H L U W c).inverse.obj T⟩
  · rintro ⟨D⟩
    let T := Binary.parts D U W
    exact ⟨T.fst, T.snd, ⟨T.iso.hom⟩⟩

end SHIGURE.Ariadne.Integrate
