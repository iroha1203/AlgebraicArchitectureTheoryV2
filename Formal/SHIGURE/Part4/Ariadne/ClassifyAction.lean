import Formal.SHIGURE.Part4.Ariadne.ClassifyTorsor

/-! # Evaluation of the cohomology action on actual repairs in Theorem 11.5

## Implementation notes

Retain the stronger action by cycles before projection to classes.
Passing to components gives a bijection with cohomology relative to
each chosen repair, while the torsor itself needs no chosen origin.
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
variable (A B C : Repair H L S)

/-- Translation before taking components adds the chosen edge cocycle. -/
theorem addCycle_coord (z : L.Z1 R S) :
    (A.addCycle z).solve.h = z.val + A.solve.h := by
  rw [addCycle, Solution.solve_realize]

/-- Recover the actual target from the full difference, before quotienting. -/
theorem addCycle_difference : B.addCycle (A.difference B) = A := by
  apply (show Function.Injective (fun P : Repair H L S => P.solve) from
    (repairEquiv H L S).injective)
  apply Solution.ext
  rw [B.addCycle_coord]
  exact sub_add_cancel A.solve.h B.solve.h

/-- Differences between actual objects add even before passage to components. -/
theorem difference_add :
    A.difference B + B.difference C = A.difference C :=
  Subtype.ext (sub_add_sub_cancel A.solve.h B.solve.h C.solve.h)

/-- The zero cycle fixes the actual repair. -/
theorem addCycle_zero : A.addCycle 0 = A := by
  apply (show Function.Injective (fun P : Repair H L S => P.solve) from
    (repairEquiv H L S).injective)
  apply Solution.ext
  rw [A.addCycle_coord]
  exact zero_add _

/-- Addition of cycles agrees with successive restoration of actual operations. -/
theorem addCycle_add (z w : L.Z1 R S) :
    A.addCycle (z + w) = (A.addCycle w).addCycle z := by
  apply (show Function.Injective (fun P : Repair H L S => P.solve) from
    (repairEquiv H L S).injective)
  apply Solution.ext
  rw [addCycle_coord, addCycle_coord, addCycle_coord]
  exact add_assoc _ _ _

/-- Choosing a repair identifies the component set with degree one. -/
def based : L.H1 S H ≃ Components H L S where
  toFun k := Components.shift k A.component
  invFun a := Components.diff a A.component
  left_inv k := Components.diff_shift k A.component
  right_inv a := Components.shift_diff a A.component

/-- Evaluate the coordinate bijection on a cycle representative. -/
theorem based_class (z : L.Z1 R S) :
    A.based (L.class1 S H z) = (A.addCycle z).component :=
  Components.shift_component z A

/-- The inverse coordinate bijection reads the actual edge difference. -/
theorem based_symm (B : Repair H L S) : A.based.symm B.component = B.gap A := rfl

/-- Evaluate the torsor action directly on representatives on both sides. -/
theorem torsor_action (hne : Nonempty (Repair H L S)) (z : L.Z1 R S) :
    (Components.torsor hne).vadd (L.class1 S H z) A.component = (A.addCycle z).component :=
  Components.shift_component z A

/-- The torsor subtraction retains the signed order of the two repairs. -/
theorem torsor_difference (hne : Nonempty (Repair H L S)) :
    (Components.torsor hne).vsub A.component B.component = A.gap B := rfl

end Repair
end SHIGURE.Ariadne
