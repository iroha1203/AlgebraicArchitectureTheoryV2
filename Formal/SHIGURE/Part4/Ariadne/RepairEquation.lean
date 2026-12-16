import Formal.SHIGURE.Part4.Ariadne.ScopeNaturality

/-! # Solutions and their translations in Theorem 11.5

## Implementation notes

Use the ambient equality for the equation, keeping the support
condition in the type of the unknown. This formulation also works
before restricting the defect to the relative group. When the fixed
face laws hold, `Layout.equation_iff` identifies the relative equation.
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

/-- The scoped equation in Theorem 11.5. -/
structure Solution (H : Frame K R) (L : Layout K) (S : Set L.Candidate) where
  /-- An edge cochain with the required support. -/
  h : L.C1 R S
  /-- The signed face equation. -/
  equation : R.d1 K h.val = -H.delta

/-- Translation by the differential of an allowed vertex cochain. -/
structure Translation (A B : Solution H L S) where
  /-- The translating vertex cochain, retained even when its differential vanishes. -/
  b : L.C0 R S
  /-- The target cochain is obtained by translation. -/
  target : B.h = A.h + L.d0 R S b

/-- At a fixed part, solutions give exactly the relative equation of Theorem 11.5. -/
theorem Solution.relative (A : Solution H L S) (e : L.P.Fixed H) :
    L.d1 R S A.h = -L.P.defect H e := (L.equation_iff S H e A.h).mpr A.equation

end SHIGURE.Ariadne
