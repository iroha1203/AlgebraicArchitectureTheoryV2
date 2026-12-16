import Formal.SHIGURE.Part4.Ariadne.CarriedModels
import Formal.SHIGURE.Part4.Ariadne.CarriedTriples

/-! # Matching the transported model operations and physical diagrams in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
open CategoryTheory.Limits SemanticChanges ConstrainedChanges
attribute [local instance] output

namespace Carried

/-- The physical repair has exactly the original regular operation coordinates. -/
theorem physical_coord (A : Recorded H L S) :
    (triple A).original.coord = read R (original A) :=
  congrArg (fun s : Solution H L S => s.h.val) (allowed A).solution.solve_realize

/-- The displayed operation at zero gives the correction on the actual displayed edge. -/
theorem displayed_edge (A : Recorded H L S) (e : Edge V) :
    (triple A).shownDiagram.data.op e = R.base e ≫ R.act (displayed A e 0) := by
  change R.base e ≫ R.act (((triple A).original.coord + R.d0 (shift A)) e) =
    R.base e ≫ R.act (read R (displayed A) e)
  rw [physical_coord, read_displayed]

/-- The actual forbidden operation is determined by the change of coordinates alone. -/
theorem displayed_forbidden (A : Recorded H L S) (e : L.Candidate) (he : e ∉ S) :
    (triple A).shownDiagram.data.op e.val = R.base e.val ≫ R.act (R.d0 (shift A) e.val) :=
  (displayed_edge A e.val).trans (congrArg (fun b => R.base e.val ≫ R.act b) (forbidden A e he))

/-- The conjugated function at zero is the actual displayed comparison component. -/
theorem gamma_app {A B : Recorded H L S} (f : A ⟶ B) (x : V) :
    ((triples H L S).map f).gamma.hom.app (Shape.vertex K x) = R.act (gamma f x 0) := by
  rw [gamma_zero, sub_eq_add_neg, R.act_add, R.act_add]
  rfl

/-- Reading back the two changes of coordinates recovers the original
translation, with zero differential on every forbidden edge. -/
theorem recovered_forbidden {A B : Recorded H L S} (f : A ⟶ B)
    (e : L.Candidate) (he : e ∉ S) :
    R.d0 (fun x => gamma f x 0 - shift B x + shift A x) e.val = 0 := by
  rw [← show (comparison f).offset = _ from funext (recover_offset f)]
  exact (comparison f).forbidden_zero f.fst.fst.hom.pointed (allowed A) (allowed B) e he

end Carried
end ActionRule
end SHIGURE.Ariadne
