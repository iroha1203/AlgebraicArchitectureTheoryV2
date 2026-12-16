import Formal.SHIGURE.Part4.Ariadne.ChangeExample
import Formal.SHIGURE.Part4.Ariadne.ChangeClassification
import Formal.SHIGURE.Part4.Ariadne.ClassifyExample

/-! # Recentring is necessary when the reference moves a forbidden edge -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
universe u
variable {G : Type u} [CommGroup G]

/-- A zero shifted defect does not overcome the original prohibition. -/
theorem shifted_obstructed (g : G) (hg : g ≠ 1) :
    ((frame g).rebase (rightOnly g)).delta = 0 ∧
      layout.class2 ∅ (frame g)
        (layout.anchoredCycle (frame g) (fixed_loop g) (round_trip g) (rightOnly g)) ≠ 0 := by
  refine ⟨shifted_zero g, ?_⟩
  rw [layout.anchored_obstruction]
  exact obstructed g hg

/-- Allowing the second edge admits the very same shifted reference. -/
theorem shifted_allowed (g : G) :
    ∃ A : Anchored (frame g) layout Set.univ (rightOnly g), A.h = 0 := by
  refine ⟨⟨0, ?_, ?_, fun _ h => (h trivial).elim⟩, rfl⟩
  · rw [shifted_zero, neg_zero]
    exact map_zero _
  · intro e he
    have z : rightOnly g e = 0 := congrFun
      (show layout.P.cut1 (selection G) (rightOnly g) = 0 from discarded g) ⟨e, he⟩
    rw [z, neg_zero]
    rfl

end SHIGURE.Ariadne.ReferenceExample
