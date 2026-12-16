import Formal.SHIGURE.Part4.Ariadne.RepairCoordinate

/-! # Mutual recovery on objects in Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

/-- Solutions retain precisely their scoped edge cochain. -/
theorem Solution.ext {A B : Solution H L S} (h : A.h = B.h) : A = B := by
  cases A
  cases B
  cases h
  rfl

namespace Repair
variable (A : Repair H L S)

/-- The fixed and forbidden operations give exactly the required zero coordinates. -/
theorem admissible : A.coord ∈ L.C1 R S := by
  have vanishes : ∀ e, A.op e = R.base e ↔ A.coord e = 0 := by
    intro e
    rw [← R.adjusted_eq_base, A.adjusted_coord]
  refine ⟨?_, fun e h => (vanishes e.val).mp (A.forbidden e h)⟩
  change L.P.cut1 R A.coord = 0
  exact funext fun e => (vanishes e.val).mp (A.fixed e.val e.property)

/-- Recover the signed equation directly from the face laws of a repair. -/
def solve : Solution H L S where
  h := ⟨A.coord, A.admissible⟩
  equation := (H.adjusted_iff A.coord).mp (by rw [A.adjusted_coord]; exact A.face)

/-- Extracting coordinates and realizing them recovers every operation and lift. -/
theorem realize_solve : A.solve.realize = A := Repair.ext A.adjusted_coord

end Repair

/-- Extracting coordinates from realized operations recovers the given solution. -/
theorem Solution.solve_realize (A : Solution H L S) : A.realize.solve = A :=
  Solution.ext (Subtype.ext (A.realize.coord_unique A.h.val rfl).symm)

/-- The bijection on objects of Theorem 11.5, valid also for empty solution sets. -/
def repairEquiv (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Repair H L S ≃ Solution H L S where
  toFun := Repair.solve
  invFun := Solution.realize
  left_inv := Repair.realize_solve
  right_inv := Solution.solve_realize

end SHIGURE.Ariadne
