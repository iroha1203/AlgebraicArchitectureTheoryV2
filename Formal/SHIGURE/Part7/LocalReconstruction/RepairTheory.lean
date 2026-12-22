import Formal.SHIGURE.Part7.LocalReconstruction.RepairVocabulary
import Formal.SHIGURE.Part1.Models

/-! # The required native Laws of Proposition 11.5a

## Implementation notes

Use the actual transport and the defect computed from the chosen lifts.
A face is an equality of terms in a singleton context. The left side
includes the defect as the last symbol. Hence checking the Law does not
require computing cochain coordinates or assuming that one carrier is
nonempty. Write the group action equations as Laws since the active
models of Proposition 11.5a already bundle them with the raw actions.
-/

noncomputable section

universe u v w t i j m n s r

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}

/-- Read an arbitrary path as a word in the named edge operations. -/
def path (H : Frame K R) {x : V} : {y : V} → Quiver.Path x y → Word H x y
  | _, .nil => input H x
  | _, .cons w e => apply (.step ⟨_, _, e⟩) (path H w)

/-- The value of the path word is the actual composite of arbitrary operations. -/
theorem value_path (H : Frame K R) (A : ActionData.{u,v,w,t,i,j,m,n,t} R) {x y : V}
    (w : Quiver.Path x y) (b : A.carrier x) :
    value A (path H w) b = ActiveOps.run A.op w b := by
  induction w with
  | nil => exact value_input A H b
  | cons w e ih =>
    change value A (apply (.step ⟨_, _, e⟩) (path H w)) b = _
    rw [value_step, ih]
    rfl

/-- The four families of required Laws of the active theory. -/
inductive Clause (H : Frame K R) : Type (max u v t s) where
  /-- The identity translation acts trivially. -/
  | unit (x : V)
  /-- Translation by a sum acts by the two successive translations. -/
  | sum (x : V) (g h : R.A x)
  /-- Each edge intertwines the actions through its own transport. -/
  | intertwine (e : Edge V) (g : R.A e.1)
  /-- The paths of a face agree after the specified defect. -/
  | face (f : K.F)

/-- These equalities of actual Chapter 1 terms apply at every input. -/
def law (H : Frame K R) : Clause H → Law (signature H)
  | .unit x => Law.equality (apply (.shift x 0) (input H x)) (input H x)
  | .sum x g h => Law.equality (apply (.shift x (g + h)) (input H x))
      (apply (.shift x g) (apply (.shift x h) (input H x)))
  | .intertwine e g =>
    Law.equality (apply (.step e) (apply (.shift e.1 g) (input H e.1)))
      (apply (.shift e.2.1 (R.edgeRho e g)) (apply (.step e) (input H e.1)))
  | .face f =>
    Law.equality (apply (.shift (K.tgt f) (H.delta f)) (path H (K.left f))) (path H (K.right f))

/-- The native presentation of the active theory at the actual frame. -/
def theory (H : Frame K R) : Theory.{max u v t s} := ⟨signature H, Clause H, law H⟩

variable (H : Frame K R) (A : ActionData.{u,v,w,t,i,j,m,n,t} R)

/-- The intertwining clauses are precisely the edge tests of Proposition 11.5a. -/
theorem intertwining_iff :
    (∀ (e : Edge V) (g : R.A e.1), (law H (.intertwine e g)).Holds (raw H A)) ↔ A.Equivariant := by
  change (∀ (e : Edge V) (g : R.A e.1),
    (Law.equality (apply (.step e) (apply (.shift e.1 g) (input H e.1)))
      (apply (.shift e.2.1 (R.edgeRho e g)) (apply (.step e) (input H e.1)))).Holds _) ↔ _
  simp only [equality_iff, value_shift, value_step, value_input]
  rfl

/-- The face test holds exactly when the two actual path evaluations satisfy
the Law with the given defect, including at parallel or empty paths. -/
theorem faces_iff :
    (∀ f, (law H (.face f)).Holds (raw H A)) ↔ A.Laws H := by
  change (∀ f, (Law.equality (apply (.shift (K.tgt f) (H.delta f)) (path H (K.left f)))
    (path H (K.right f))).Holds _) ↔ _
  simp only [equality_iff, value_shift, value_path]
  rfl

/-- The native model test is equivalent to all remaining tests on action data. -/
theorem holds_iff :
    (theory H).Holds (raw H A) ↔ A.Equivariant ∧ A.Laws H := by
  rw [Theory.holds_iff, ← intertwining_iff H, ← faces_iff]
  constructor
  · exact fun h => ⟨fun e g => h (.intertwine e g), fun f => h (.face f)⟩
  · rintro ⟨he, hf⟩ clause
    cases clause with
    | unit x =>
      exact (equality_iff A (apply (.shift x 0) (input H x)) (input H x)).mpr
        (A.action x).zero_vadd
    | sum x g h =>
      exact (equality_iff A (apply (.shift x (g + h)) (input H x))
        (apply (.shift x g) (apply (.shift x h) (input H x)))).mpr ((A.action x).add_vadd g h)
    | intertwine e g => exact he e g
    | face f => exact hf f

/-- An actual model of the Chapter 1 native theory, on universe lifts of the active carriers. -/
def model (M : ActionRule.Models H) : Model (theory H) :=
  ⟨raw H M.toActionData, (holds_iff H M.toActionData).mpr ⟨M.equivariant, M.laws⟩⟩

end SHIGURE.Reconstruction.RepairRule.Native
