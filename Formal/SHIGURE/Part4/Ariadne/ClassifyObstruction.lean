import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups
import Formal.SHIGURE.Part4.Ariadne.RepairEquivalence

/-! # The obstruction criterion for actual repairs in Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace Layout
variable (L : Layout K) (H : Frame K R) (S : Set L.Candidate)
  (e : L.P.Fixed H) (a : H.Coherent)

/-- A representative of the positive defect class is exact precisely
when the signed repair equation has a solution. -/
theorem solution_iff : Nonempty (Solution H L S) ↔ L.obstruction S H e a = 0 := by
  rw [L.obstruction_eq, L.class2_zero_iff]
  constructor
  · rintro ⟨A⟩
    exact ⟨-A.h, by rw [map_neg, A.relative e, neg_neg]; rfl⟩
  · rintro ⟨h, hh⟩
    refine ⟨⟨-h, (L.equation_iff S H e _).mp ?_⟩⟩
    rw [map_neg, hh]
    rfl

/-- The first equivalence in (11.5) for the actual groupoid of repairs. -/
theorem repair_iff : Nonempty (Repair H L S) ↔ L.obstruction S H e a = 0 :=
  (repairEquiv H L S).nonempty_congr.trans (L.solution_iff H S e a)

end Layout
end SHIGURE.Ariadne
