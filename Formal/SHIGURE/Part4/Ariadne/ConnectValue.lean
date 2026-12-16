import Formal.SHIGURE.Part4.Ariadne.ConnectLift
import Formal.SHIGURE.Part4.Ariadne.ConnectDifferential

/-! # The signed connecting identity of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Connect
open CategoryTheory Quiver Limits LocalKernel Mayer Gap
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- Applying the connecting homomorphism to the right-minus-left class
gives the positive global defect in the long exact sequence of (11.6). -/
theorem value (A : LocalRepair H P U) (B : LocalRepair H P W)
    (c : Closed.Covers (pieces U W)) (e : P.Fixed H) (a : H.Coherent) :
    connecting P U W H c (overlapClass A B) = defectClass P H e a :=
  (short_exact P U W H c).δ_apply 1 2 rfl (ULift.up (z A B)) (native_closed A B)
    (negativePair A B) (lift_image A B) (ULift.up (P.defect H e)) (lift_d A B e)
    3 ((ComplexShape.up ℕ).next_eq' rfl)

end SHIGURE.Ariadne.Connect
