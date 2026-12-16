import Formal.SHIGURE.Part4.Ariadne.RigidData

/-! # Recovering actual lifts from a strict diagram in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


/-- A repair specifies an actual diagram and has the required projection on every edge. -/
def Repair.rigid (A : Repair H L S) : Rigid H L S where
  data := ⟨A.op, fun f => (H.compare f).val, A.face⟩
  compare _ := rfl
  admissible e := R.admissible_of_lift e _ (A.lift e) (A.over e) (A.factor e)
  fixed := A.fixed
  forbidden := A.forbidden

namespace Rigid
variable (A : Rigid H L S)

/-- The lift derived from the edge and the strong lifting property. -/
def lift (e : Edge V) : Vertical (p ⋙ q) (X e.2.1) :=
  ((R.admissible_iff e _).mp (A.admissible e)).choose

/-- The recovered lift has the specified core and realizes exactly the given edge. -/
theorem lift_spec (e : Edge V) : projection p q _ (A.lift e) = R.core e ∧
    A.data.op e = R.original e ≫ arrow (A.lift e) :=
  ((R.admissible_iff e _).mp (A.admissible e)).choose_spec.1

/-- Recover an actual repair by reading the diagram. -/
def repair : Repair H L S where
  lift := A.lift
  op := A.data.op
  over e := (A.lift_spec e).1
  factor e := (A.lift_spec e).2
  face f := by
    have h := A.data.law f
    rw [A.compare] at h
    exact h
  fixed := A.fixed
  forbidden := A.forbidden

/-- The comparison is fixed, hence the edge map determines the diagram. -/
theorem ext {A B : Rigid H L S} (h : A.data.op = B.data.op) : A = B := by
  have he : A.data = B.data := Shape.Diagram.ext h
    (funext fun f => (A.compare f).trans (B.compare f).symm)
  rcases A with ⟨⟨_, _, _⟩, _, _⟩
  rcases B with ⟨⟨_, _, _⟩, _, _⟩
  cases he
  rfl

end Rigid

/-- On objects the two constructions are mutually inverse. -/
def rigidEquiv (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Repair H L S ≃ Rigid H L S where
  toFun := Repair.rigid
  invFun := Rigid.repair
  left_inv _ := Repair.ext rfl
  right_inv _ := Rigid.ext rfl

end SHIGURE.Ariadne
