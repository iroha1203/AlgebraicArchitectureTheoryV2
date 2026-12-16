import Formal.SHIGURE.Part4.Ariadne.RepairInclusion
import Formal.SHIGURE.Part4.Ariadne.GapExample
import Formal.SHIGURE.Part4.Ariadne.GapCriterion

/-! # Detection of distinct loop operations by the class of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The class of two identical repairs vanishes on the repeated whole cover. -/
theorem constantLoops_zero (g : G) :
    Gap.overlapClass (constantLoops g) (constantLoops g) = 0 :=
  (Gap.reident_iff _ _).mp ((constantLoops_reident_iff g g).mpr rfl)

/-- Distinct local operations can give a nonzero class even though a
global repair exists, for instance the unadjusted one on these loops. -/
theorem constantLoops_ne (g h : G) (hne : g ≠ h) :
    Gap.overlapClass (constantLoops g) (constantLoops h) ≠ 0 ∧
      Nonempty (Repair (frame (1 : G)) freeLayout Set.univ) :=
  ⟨fun e => hne ((constantLoops_reident_iff g h).mp ((Gap.reident_iff _ _).mpr e)),
    ⟨(repairInclusion freeLayout _ (Set.empty_subset _)).obj (staticRepair G)⟩⟩

end SHIGURE.Ariadne.ReferenceExample
