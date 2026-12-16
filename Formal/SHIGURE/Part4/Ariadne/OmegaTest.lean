import Formal.SHIGURE.Part4.Ariadne.OmegaExample
import Formal.SHIGURE.Part4.Ariadne.OmegaValue

/-! # The two different vanishing conditions on a repeated cover in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- A specified comparison fails, yet the obstruction to finding some
compatible pair is zero on these same pieces. -/
theorem constantLoops_quotient (g h : G) (hne : g ≠ h) :
    Gap.overlapClass (constantLoops g) (constantLoops h) ≠ 0 ∧
      Omega.obstruction (constantLoops g) (constantLoops h) = 0 := by
  obtain ⟨hu, hz⟩ := constantLoops_connect_kernel g h hne
  refine ⟨hu, ?_⟩
  apply (Omega.equivalence freeLayout.P _ _ (frame (1 : G)) doubleWhole).injective
  rw [map_zero]
  apply Subtype.ext
  exact (Omega.equivalence_project _ _ _ _ doubleWhole _).trans hz

end SHIGURE.Ariadne.ReferenceExample
