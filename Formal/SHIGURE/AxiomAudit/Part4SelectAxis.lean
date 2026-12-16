import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisData
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisEmpty
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisExample
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisFull
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisPair
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisReassembly
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisRestore

/-! # Kernel audit for selection of an axis in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4SelectAxis

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Residual.Rest,
  SHIGURE.Transition.Residual.incident,
  SHIGURE.Transition.Residual.away,
  SHIGURE.Transition.Residual.Separated,
  SHIGURE.Transition.Residual.take,
  SHIGURE.Transition.Residual.select,
  SHIGURE.Transition.Residual.emptyComparison,
  SHIGURE.Transition.Residual.emptyComparison_obj,
  SHIGURE.Transition.Residual.emptyComparison_map,
  SHIGURE.Transition.Residual.emptyComparison_equiv,
  SHIGURE.Transition.Residual.reselect,
  SHIGURE.Transition.Residual.reselect_app,
  SHIGURE.Transition.Residual.select_equiv,
  SHIGURE.Transition.Grid.UnitExample.axes,
  SHIGURE.Transition.Grid.UnitExample.tests,
  SHIGURE.Transition.Grid.UnitExample.chooseAxis,
  SHIGURE.Transition.Grid.UnitExample.selection_contrast,
  SHIGURE.Transition.Residual.select_obj_θ,
  SHIGURE.Transition.Residual.select_obj_η,
  SHIGURE.Transition.Residual.select_map_app,
  SHIGURE.Transition.Residual.selectFullyFaithful,
  SHIGURE.Transition.Residual.select_preimage_app,
  SHIGURE.Transition.Face.pairIso,
  SHIGURE.Transition.Face.incident,
  SHIGURE.Transition.Face.incident_iff,
  SHIGURE.Transition.Residual.reassemble,
  SHIGURE.Transition.Residual.reassemble_map,
  SHIGURE.Transition.Residual.reselectIso,
  SHIGURE.Transition.Residual.reassemble_equiv,
  SHIGURE.Transition.Residual.restoreEdge,
  SHIGURE.Transition.Residual.restoreEdge_self,
  SHIGURE.Transition.Residual.restoreEdge_rest,
  SHIGURE.Transition.Residual.incident_both,
  SHIGURE.Transition.Residual.restore_mixed,
  SHIGURE.Transition.Residual.restore
]

end SHIGURE.AxiomAudit.Part4SelectAxis

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SelectAxis
