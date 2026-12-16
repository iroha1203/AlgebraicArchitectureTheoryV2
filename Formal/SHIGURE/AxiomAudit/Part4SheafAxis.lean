import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisBase
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisCounit
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisEdge
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisExchange
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisGlobal
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisSlots
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisTests

/-! # Kernel audit for declaration tests on the original sheaves of Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4SheafAxis

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafSupport.baseCharts,
  SHIGURE.SheafSupport.basePairs,
  SHIGURE.SheafSupport.baseChange,
  SHIGURE.SheafSupport.baseChange_transition,
  SHIGURE.SheafSupport.edge_baseChange,
  SHIGURE.SheafSupport.baseChange_map_onSort,
  SHIGURE.SheafSupport.inverse_square,
  SHIGURE.SheafSupport.valid_baseChange,
  SHIGURE.SheafSupport.valid_iff_openCover,
  SHIGURE.SheafSupport.baseChange_hom_ext,
  SHIGURE.SheafSupport.marking_inv,
  SHIGURE.SheafSupport.edge,
  SHIGURE.SheafSupport.component_comm,
  SHIGURE.SheafSupport.AxisExample.charts,
  SHIGURE.SheafSupport.AxisExample.along,
  SHIGURE.SheafSupport.AxisExample.back,
  SHIGURE.SheafSupport.AxisExample.sample,
  SHIGURE.SheafSupport.AxisExample.contrast,
  SHIGURE.SheafSupport.baseCompareIso,
  SHIGURE.SheafSupport.edge_compare,
  SHIGURE.SheafSupport.carrier,
  SHIGURE.SheafSupport.marking,
  SHIGURE.SheafSupport.marking_naturality,
  SHIGURE.SheafSupport.marking_square,
  SHIGURE.SheafSupport.valid_iff_edges
]

end SHIGURE.AxiomAudit.Part4SheafAxis

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafAxis
