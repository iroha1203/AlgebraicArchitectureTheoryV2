import Formal.SHIGURE.Part4.Ariadne.ClassifyObstruction
import Formal.SHIGURE.Part4.Ariadne.RepairExample
import Formal.SHIGURE.Part4.Ariadne.PastingExample

/-! # A specified obstruction removed by allowing one edge in (11.5) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
universe u
variable {G : Type u} [CommGroup G]

/-- The distinguished class is nonzero without permission. -/
theorem obstructed (g : G) (h : g ≠ 1) :
    layout.obstruction ∅ (frame g) (fixed_loop g) (round_trip g) ≠ 0 := by
  intro a
  obtain ⟨A⟩ := (layout.repair_iff _ _ _ _).mpr a
  exact (no_repair g h).false A

/-- Permission kills exactly that class, with the same actual comparison. -/
theorem unobstructed (g : G) :
    layout.obstruction Set.univ (frame g) (fixed_loop g) (round_trip g) = 0 :=
  (layout.repair_iff _ _ _ _).mp ⟨repair g⟩

end SHIGURE.Ariadne.ReferenceExample
