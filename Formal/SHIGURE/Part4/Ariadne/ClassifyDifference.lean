import Formal.SHIGURE.Part4.Ariadne.ClassifyObstruction
import Mathlib.CategoryTheory.IsomorphismClasses

/-! # Differences of actual repairs in Theorem 11.5

## Implementation notes

Use mathlib's isomorphism setoid on actual repairs. In a groupoid,
isomorphism is equivalent to the existence of an arrow, so that
this quotient computes its components. Compute differences before
passing to that quotient.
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

/-- The actual isomorphism classes in (11.5). -/
abbrev Components (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :=
  Quotient (isIsomorphicSetoid (Repair H L S))

namespace Repair
variable (A B C : Repair H L S)

/-- The component of a repair. -/
def component : Components H L S := Quotient.mk _ A

/-- The difference of the two corrections is a cocycle. -/
def difference : L.Z1 R S :=
  ⟨A.solve.h - B.solve.h, by
    change L.d1 R S _ = 0
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    exact A.solve.equation.trans B.solve.equation.symm⟩

/-- The class of the difference in degree one. -/
def gap : L.H1 S H := L.class1 S H (A.difference B)

/-- The difference is additive along any three repairs. -/
theorem gap_add : A.gap B + B.gap C = A.gap C := by
  rw [gap, gap, gap, ← map_add]
  exact congrArg _ (Subtype.ext (sub_add_sub_cancel A.solve.h B.solve.h C.solve.h))

/-- A zero difference class supplies the translating vertex cochain, and conversely. -/
theorem gap_zero_iff : A.gap B = 0 ↔ Nonempty (B ⟶ A) := by
  rw [gap, L.class1_zero_iff, (reidentEquiv B A).nonempty_congr]
  change (∃ b, L.d0 R S b = A.solve.h - B.solve.h) ↔ Nonempty (Translation B.solve A.solve)
  constructor
  · rintro ⟨b, e⟩
    exact ⟨⟨b, by rw [e, add_sub_cancel]⟩⟩
  · rintro ⟨f⟩
    exact ⟨f.b, by rw [f.target, add_sub_cancel_left]⟩

/-- Two repairs are in the same component exactly when their difference is exact. -/
theorem component_eq : A.component = B.component ↔ A.gap B = 0 := by
  rw [gap_zero_iff, eq_comm]
  exact Quotient.eq.trans Groupoid.isIsomorphic_iff_nonempty_hom

end Repair
end SHIGURE.Ariadne
