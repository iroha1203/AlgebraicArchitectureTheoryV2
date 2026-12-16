import Formal.SHIGURE.Part4.Ariadne.CarriedData

/-! # Comparisons under a change of origins in Proposition 11.5a

## Implementation notes

Conjugation preserves the squares on all inputs. The test on the fixed
part is first calculated for an arbitrary translation parameter, before
using the pointedness of comparisons in the conditional family.
-/

noncomputable section
namespace SHIGURE.Ariadne.ActionRule.Carried
open CategoryTheory Quiver
attribute [local instance] output
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {Base : Type i} [Category.{j} Base] {D : Type m} [Category.{n} D]
  {p : E ⥤ Base} {q : Base ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate}
  {H : Frame K R} {A B : Recorded H L S}

/-- The conjugated vertex functions intertwine the displayed operations. -/
def gammaMap (f : A ⟶ B) : RegularMap R (displayed A) (displayed B) where
  app := gamma f
  equivariant x g b := by
    unfold gamma
    rw [add_sub_assoc, (comparison f).equivariant, add_assoc]
  square e b := by
    unfold gamma displayed
    rw [add_sub_cancel_right, add_sub_cancel_right, (comparison f).square]

/-- The transported comparison has coordinate `t' + b - t` at every vertex. -/
theorem gamma_zero (f : A ⟶ B) (x : V) :
    gamma f x 0 = shift B x + (comparison f).offset x - shift A x := by
  rw [gamma, (comparison f).translation, sub_add_eq_add_sub, zero_add,
    sub_add_eq_add_sub, add_comm ((comparison f).offset x)]

/-- Subtract the target shift and restore the source shift to recover `b`. -/
theorem recover_offset (f : A ⟶ B) (x : V) :
    (comparison f).offset x = gamma f x 0 - shift B x + shift A x := by
  rw [gamma_zero, sub_add_eq_add_sub, sub_add_cancel, add_sub_cancel_left]

/-- Recover the original comparison at an arbitrary input by inverse conjugation. -/
theorem recover_app (f : A ⟶ B) (x : V) (a : R.A x) :
    (comparison f).app x a = gamma f x (a + shift A x) - shift B x := by
  rw [gamma, add_sub_cancel_right, add_sub_cancel_right]

/-- An arbitrary vertex translation respects the two fixed identifications
after transport precisely when its original parameter vanishes. -/
theorem fixed_iff (A B : Recorded H L S) (x : L.P.Point) (b : R.A x.val) :
    alpha B x + (shift B x.val + b - shift A x.val) = alpha A x ↔ b = 0 := by
  unfold alpha
  rw [← add_sub_assoc, ← add_assoc, neg_add_cancel, zero_add, sub_eq_add_neg]
  constructor
  · intro h
    exact add_right_cancel (h.trans (zero_add _).symm)
  · intro h
    rw [h, zero_add]

/-- Apply the fixed identification test to the actual comparison at zero. -/
theorem gamma_fixed_iff (f : A ⟶ B) (x : L.P.Point) :
    alpha B x + gamma f x.val 0 = alpha A x ↔ (comparison f).offset x.val = 0 := by
  rw [gamma_zero]
  exact fixed_iff A B x _

/-- Every comparison in the recorded family preserves the fixed identifications. -/
theorem gamma_fixed (f : A ⟶ B) (x : L.P.Point) :
    alpha B x + gamma f x.val 0 = alpha A x :=
  (gamma_fixed_iff f x).mpr (f.fst.fst.hom.pointed x.val x.mem)

end SHIGURE.Ariadne.ActionRule.Carried
