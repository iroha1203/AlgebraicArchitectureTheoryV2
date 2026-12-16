import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference

/-! # Taking differences on the isomorphism classes in Theorem 11.5

## Implementation notes

Use the equation for a difference to characterize translation on
components. This gives a canonical action without selecting a global
origin, even when no repair exists.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace Repair

/-- Every cocycle can be added to an actual repair. -/
def addCycle (A : Repair H L S) (z : L.Z1 R S) : Repair H L S :=
  Solution.realize (H := H) (L := L) (S := S) {
    h := z.val + A.solve.h
    equation := by
      have e : R.d1 K z.val.val = 0 :=
        congrArg Subtype.val (show L.d1 R S z.val = 0 from z.property)
      change R.d1 K (z.val.val + A.solve.h.val) = _
      rw [map_add, e, zero_add, A.solve.equation]
  }

/-- The difference with the starting object reads off the specified cocycle. -/
theorem difference_addCycle (A : Repair H L S) (z : L.Z1 R S) :
    (A.addCycle z).difference A = z := by
  apply Subtype.ext
  change (A.addCycle z).solve.h - A.solve.h = z.val
  rw [addCycle, Solution.solve_realize]
  exact add_sub_cancel_right z.val A.solve.h

end Repair

namespace Components

/-- Signed difference of components, calculated from any representatives. -/
def diff (a b : Components H L S) : L.H1 S H :=
  Quotient.liftOn₂ a b Repair.gap (by
    intro A B C D ac bd
    have u := (A.component_eq C).mp (Quotient.sound ac)
    have v := (B.component_eq D).mp (Quotient.sound bd)
    have h := (A.gap_add B D).trans (A.gap_add C D).symm
    rwa [u, v, add_zero, zero_add] at h)

/-- Evaluate the difference on actual repairs. -/
theorem diff_component (A B : Repair H L S) :
    diff A.component B.component = A.gap B := rfl

/-- Differences of components satisfy the additivity identity. -/
theorem diff_add (a b c : Components H L S) :
    diff a b + diff b c = diff a c := by
  exact Quotient.inductionOn₃ a b c Repair.gap_add

/-- The zero class is the complete equality test on components. -/
theorem diff_zero_iff (a b : Components H L S) :
    diff a b = 0 ↔ a = b := by
  exact Quotient.inductionOn₂ a b fun A B => (A.component_eq B).symm

/-- Differences from any given component parametrize the components bijectively. -/
theorem diff_bijective (b : Components H L S) :
    Function.Bijective (fun a => diff a b) := by
  constructor
  · intro x y h
    have e := diff_add x y b
    rw [show diff x b = diff y b from h, add_eq_right] at e
    exact (diff_zero_iff x y).mp e
  · intro k
    obtain ⟨z, rfl⟩ := Cohomology.onto (L.d0 R S) (L.d1 R S) (L.d1_d0 S H) k
    induction b using Quotient.inductionOn with
    | _ B =>
      exact ⟨(B.addCycle z).component, congrArg (L.class1 S H) (B.difference_addCycle z)⟩

end Components
end SHIGURE.Ariadne
