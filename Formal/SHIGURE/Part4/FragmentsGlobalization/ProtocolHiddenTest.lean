import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolLeftMap

/-! # Tests for the prescribed class in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol CountableTower
namespace Prefix

/-- Despite stagewise vanishing, the actual class is nonzero in the
original complex, with a nonzero preimage in (13.2). -/
theorem alternating_hidden :
    classMap alternating ≠ 0 ∧
    (∀ n, homologyMap (regrade.map (projection (prefixStage ℤ) n)) 1
      (classMap alternating) = 0) ∧
    ∃ x, x ≠ 0 ∧ exactRow.f x = classMap alternating := by
  have h : classMap alternating ≠ 0 :=
    fun e => alternating_class_ne_zero ((class_zero alternating).mp e)
  obtain ⟨x,hx⟩ := from_left alternating
  refine ⟨h,hidden alternating, x,?_,hx⟩
  intro e
  exact h (hx.symm.trans (by rw [e,map_zero]))

/-- The explicit preimage in the fixed terminal coordinates is nonzero. -/
theorem alternating_preimage :
    toL1 (Milnor.cohomology level restriction 0) (stageClasses alternating) ≠ 0 ∧
    exactRow.f (toL1 (Milnor.cohomology level restriction 0) (stageClasses alternating)) =
      classMap alternating := by
  refine ⟨?_,left_apply alternating⟩
  intro h
  exact alternating_hidden.1 ((left_apply alternating).symm.trans (by rw [h,map_zero]))

/-- The homogeneous choice gives zero in the very same global group. -/
theorem homogeneous_zero : classMap 0 = 0 := map_zero _

end Prefix

end SHIGURE.Protocol
