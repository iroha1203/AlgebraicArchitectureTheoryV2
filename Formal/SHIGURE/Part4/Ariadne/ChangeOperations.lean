import Formal.SHIGURE.Part4.Ariadne.ChangeEquivalence
import Formal.SHIGURE.Part4.Ariadne.ChangeAllLifts

/-! # Restoration of actual operations and all vertex components in Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (a : R.C1)

/-- The new correction on each edge is the old correction minus the shift. -/
theorem anchored_coord (A : Repair H L S) :
    ((anchoredEquivalence H L S a).functor.obj A).h = A.coord - a := rfl

/-- The coordinate computed directly from the chosen lift has the same value. -/
theorem anchored_ratio (A : Repair H L S) :
    (R.rebase a).liftDifference A.lift A.over =
      ((anchoredEquivalence H L S a).functor.obj A).h :=
  R.rebase_liftDifference A.lift A.over a

/-- The inverse restores the complete edge correction before imposing any quotient. -/
theorem anchored_inverse_coord (A : Anchored H L S a) :
    ((anchoredEquivalence H L S a).inverse.obj A).coord = A.h + a :=
  (A.restore.realize.coord_unique A.restore.h.val rfl).symm

/-- The new coordinates recover the same lifts without any choice of representatives. -/
theorem anchored_lift (A : Anchored H L S a) :
    ((anchoredEquivalence H L S a).inverse.obj A).lift = (R.rebase a).newLift A.h :=
  (R.rebase_newLift a A.h).symm

/-- The restored repair uses exactly the operations obtained in the new coordinates. -/
theorem anchored_op (A : Anchored H L S a) :
    ((anchoredEquivalence H L S a).inverse.obj A).op = (R.rebase a).adjusted A.h :=
  (R.rebase_adjusted a A.h).symm

/-- Every forward vertex label is the given physical reidentification. -/
theorem anchored_app {A B : Repair H L S} (f : A ⟶ B) (x : V) :
    R.vertical (((anchoredEquivalence H L S a).functor.map f).b.val x) = f.app x := rfl

/-- Every inverse vertex label is also preserved. -/
theorem anchored_inverse_app {A B : Anchored H L S a} (f : A ⟶ B) (x : V) :
    ((anchoredEquivalence H L S a).inverse.map f).app x = R.vertical (f.b.val x) := rfl

end SHIGURE.Ariadne
