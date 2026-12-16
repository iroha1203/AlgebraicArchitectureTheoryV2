import Formal.SHIGURE.Part4.Ariadne.IntegrateExample
import Formal.SHIGURE.Part4.Ariadne.IntegrateCriterion

/-! # Replacing an incompatible repair on a whole cover in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample

/-- The first class detects failure of the specified comparison.
The second is unchanged by replacing the right repair and gives a global repair. -/
theorem recover_loops {G : Type*} [CommGroup G] (g h : G) (hne : g ≠ h) :
    Gap.overlapClass (constantLoops g) (constantLoops h) ≠ 0 ∧
      Omega.obstruction (constantLoops g) (constantLoops h) =
        Omega.obstruction (constantLoops g) (constantLoops g) ∧
      Nonempty (Repair (frame (1 : G)) freeLayout Set.univ) := by
  obtain ⟨_, _, hu, hz⟩ := replace_second g h hne
  have e := Integrate.independent (constantLoops g) (constantLoops g)
    (constantLoops h) (constantLoops g) doubleWhole
  refine ⟨hu, e, (Integrate.repair_iff freeLayout (constantLoops g) (constantLoops h) doubleWhole).mp ?_⟩
  rw [e, Omega.obstruction, hz, map_zero]

end SHIGURE.Ariadne.ReferenceExample
