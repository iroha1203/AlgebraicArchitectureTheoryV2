import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBase
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBundles
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisEdge
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisExchange
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisFamilyExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisIdentity
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisMaps
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisTests

/-! # Kernel audit for polynomial declaration tests in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4PolyAxis

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolySupport.edge,
  SHIGURE.PolySupport.baseCharts,
  SHIGURE.PolySupport.basePairs,
  SHIGURE.PolySupport.baseChange,
  SHIGURE.PolySupport.baseChange_map_onSort,
  SHIGURE.PolySupport.bundle_ext,
  SHIGURE.PolySupport.valid_baseChange,
  SHIGURE.PolySupport.valid_iff_family,
  SHIGURE.PolySupport.valid_iff_fppf,
  SHIGURE.PolySupport.valid_iff_openCover,
  SHIGURE.PolySupport.edge_baseChange,
  SHIGURE.PolySupport.edge_compare,
  SHIGURE.PolySupport.AxisExample.contrast,
  SHIGURE.PolySupport.baseCompareIso,
  SHIGURE.PolySupport.baseCompareIso_hom,
  SHIGURE.PolySupport.AxisExample.family_contrast,
  SHIGURE.PolySupport.id_faithful,
  SHIGURE.PolySupport.baseChange_hom_ext,
  SHIGURE.PolySupport.fppf_hom_ext,
  SHIGURE.PolySupport.openCover_hom_ext,
  SHIGURE.PolySupport.component_hom,
  SHIGURE.PolySupport.valid_iff_edges
]

end SHIGURE.AxiomAudit.Part4PolyAxis

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolyAxis
