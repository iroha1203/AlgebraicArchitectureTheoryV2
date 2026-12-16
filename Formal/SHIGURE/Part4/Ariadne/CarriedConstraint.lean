import Formal.SHIGURE.Part4.Ariadne.CarriedPhysical

/-! # Reflecting the forbidden-edge test for the transported comparisons -/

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

/-- The transported condition and the original condition are equivalent for
every possible comparison parameter, before testing it on admissible endpoints. -/
theorem differential_iff (A B : Recorded H L S) (b : R.C0) (e : Edge V) :
    R.d0 (shift B + b - shift A) e = R.d0 (shift B) e - R.d0 (shift A) e ↔ R.d0 b e = 0 := by
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, sub_left_inj, add_eq_left]

/-- Apply the two-way test to the actual conjugated functions. -/
theorem gamma_differential_iff {A B : Recorded H L S} (f : A ⟶ B) (e : Edge V) :
    R.d0 (fun x => gamma f x 0) e = R.d0 (shift B) e - R.d0 (shift A) e ↔
      R.d0 (comparison f).offset e = 0 := by
  have h : (fun x => gamma f x 0) = shift B + (comparison f).offset - shift A :=
    funext (gamma_zero f)
  rw [h, differential_iff]

/-- On a forbidden edge the displayed differential is exactly the difference
of the transported prescribed values. -/
theorem gamma_forbidden {A B : Recorded H L S} (f : A ⟶ B) (e : L.Candidate) (he : e ∉ S) :
    R.d0 (fun x => gamma f x 0) e.val = read R (displayed B) e.val - read R (displayed A) e.val := by
  rw [forbidden A e he, forbidden B e he, gamma_differential_iff]
  exact (comparison f).forbidden_zero f.fst.fst.hom.pointed (allowed A) (allowed B) e he

end Carried
end ActionRule
end SHIGURE.Ariadne
