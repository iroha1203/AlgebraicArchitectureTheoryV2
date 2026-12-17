import Formal.SHIGURE.Part4.Ariadne.ParallelRepairGlobal
import Formal.SHIGURE.Part4.Ariadne.ParallelInputCover

/-! # Two independently adjustable edges and their Law in Corollary 11.25

## Implementation notes

Release all fixed operations of Example 11.18 and use identity baselines.
The false face says x = y. The true face is internal and copies x to a
third edge, so it imposes no condition on the choice of x alone.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement.MissingLaw
open CategoryTheory AffineTower ParallelEdges
local notation "R" => ops (0 : Bool → F)

/-- Every edge is adjustable, with no fixed or forbidden operation. -/
def layout : Layout cells where
  P := released
  candidates := ∅
  outside _ h := h.elim

/-- Actual global repairs with both Laws. -/
abbrev Global := Repair (diagram 0) layout Set.univ

/-- Read all three translation values from the actual repair. -/
abbrev rows := repairRows R R cells (fun _ => 0) (aligned 0) layout Set.univ

/-- The false face is precisely the equality of the two displayed values. -/
theorem equal (a : Global) : (rows a).val e = (rows a).val (side false) := by
  have h := congrFun (rows a).property.2.2 false
  rw [absolute_d,Pi.neg_apply,defect,neg_neg] at h
  exact sub_eq_zero.mp h

/-- A common value always realizes both faces. -/
def constant (x : F) : Global := by
  refine rows.symm ⟨fun _ => x,fun _ h => h.elim,fun _ h => (h trivial).elim,?_⟩
  funext i
  rw [absolute_d,sub_self,Pi.neg_apply,defect,neg_neg]
  rfl

/-- No loss occurs when restoring actual operations from a constant row. -/
theorem at_constant (x : F) (d : Edge Vertex) : (rows (constant x)).val d = x := by
  unfold constant
  rw [Equiv.apply_symm_apply]

end SHIGURE.Ariadne.Replacement.MissingLaw
