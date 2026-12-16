import Formal.SHIGURE.Part4.Ariadne.RepairData
import Formal.SHIGURE.Part4.Ariadne.RepairEquation

/-! # Realizing the solutions of Theorem 11.5 on the given operations -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

/-- An adjusted operation is the reference operation exactly for
the zero edge correction. -/
theorem Selection.adjusted_eq_base (R : Selection p q X) (h : R.C1) (e : Edge V) :
    R.adjusted h e = R.base e ↔ h e = 0 := by
  constructor
  · intro a
    have hl : Strong p (R.base e) :=
      Strong.first (R.base_strong e) (R.base_projected e)
    apply R.cancel_act hl
    rw [R.act_zero, Category.comp_id]
    exact a
  · intro a
    change R.base e ≫ R.act (h e) = R.base e
    rw [a, R.act_zero, Category.comp_id]

/-- The forward construction from an allowed solution to actual repair data. -/
def Solution.realize (A : Solution H L S) : Repair H L S where
  lift := R.newLift A.h.val
  op := R.adjusted A.h.val
  over := R.newLift_over _
  factor := R.adjusted_eq _
  face := (H.adjusted_iff _).mpr A.equation
  fixed e he := (R.adjusted_eq_base _ _).mpr
    (congrFun (show L.P.cut1 R A.h.val = 0 from A.h.property.1) ⟨e, he⟩)
  forbidden e he := (R.adjusted_eq_base _ _).mpr (A.h.property.2 e he)

end SHIGURE.Ariadne
