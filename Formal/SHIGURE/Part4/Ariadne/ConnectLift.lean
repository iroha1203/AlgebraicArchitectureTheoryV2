import Formal.SHIGURE.Part4.Ariadne.ConnectData

/-! # Lifting the overlap cocycle along the difference map of (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.Connect
open CategoryTheory Quiver Limits LocalKernel Mayer Gap
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- For the two prescribed repairs in Theorem 11.6, negating both corrections
reverses the subtraction in (11.6) and lifts the signed cocycle of (11.7). -/
theorem lift_image (A : LocalRepair H P U) (B : LocalRepair H P W) :
    (Mayer.difference P U W H).f 1 (negativePair A B) = ULift.up (Gap.z A B) := by
  rw [Mayer.difference_apply, negativePair_coordinates]
  have h : res1 P R (U.inter_left W) (-A.solve.h) -
      res1 P R (U.inter_right W) (-B.solve.h) = Gap.z A B := by
    rw [map_neg, map_neg, neg_sub_neg, Gap.z_eq]
  exact congrArg ULift.up h

end SHIGURE.Ariadne.Connect
