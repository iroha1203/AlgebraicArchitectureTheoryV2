import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.TowerNativeData
import Formal.SHIGURE.Part4.Ariadne.TowerNativeMap
import Formal.SHIGURE.Part4.Ariadne.TowerNativeRaised
import Formal.SHIGURE.Part4.Ariadne.TowerNativeSame
import Formal.SHIGURE.Part4.Ariadne.TowerPathCorrection
import Formal.SHIGURE.Part4.Ariadne.TowerPathData
import Formal.SHIGURE.Part4.Ariadne.TowerPathScript
import Formal.SHIGURE.Part4.Ariadne.TowerPathTransport
import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveData
import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveIdentity
import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveKernel
import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveProjection
import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveTest
import Formal.SHIGURE.Part4.Ariadne.TowerScopeData
import Formal.SHIGURE.Part4.Ariadne.TowerScopeDiff
import Formal.SHIGURE.Part4.Ariadne.TowerScopeFixed
import Formal.SHIGURE.Part4.Ariadne.TowerScopeRelative

/-! # Kernel audit for the complex comparison of Construction 11.20 -/

namespace SHIGURE.AxiomAudit.Part4Tower

/-- The Section 11.10 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.TowerMap.Preserves.component,
  SHIGURE.Ariadne.TowerMap.Preserves.square,
  SHIGURE.Ariadne.TowerMap.Preserves.comparison,
  SHIGURE.Ariadne.TowerMap.Preserves.natural,
  SHIGURE.Ariadne.TowerMap.Comparison,
  SHIGURE.Ariadne.TowerMap.Comparison.native,
  SHIGURE.Ariadne.TowerMap.enlarge,
  SHIGURE.Ariadne.TowerMap.Comparison.raised,
  SHIGURE.Ariadne.TowerMap.Comparison.raised_apply,
  SHIGURE.Ariadne.TowerMap.Preserves.raised,
  SHIGURE.Ariadne.TowerMap.Preserves.raised_apply,
  SHIGURE.Ariadne.TowerMap.Preserves.raised_natural,
  SHIGURE.Ariadne.TowerMap.Preserves.native,
  SHIGURE.Ariadne.TowerMap.Preserves.native_apply,
  SHIGURE.Ariadne.TowerMap.Preserves.native_natural,
  SHIGURE.Ariadne.TowerMap.Preserves.correction,
  SHIGURE.Ariadne.TowerMap.Preserves.d0,
  SHIGURE.Ariadne.TowerMap.Preserves.d1,
  SHIGURE.Ariadne.TowerMap.map0,
  SHIGURE.Ariadne.TowerMap.map1,
  SHIGURE.Ariadne.TowerMap.map2,
  SHIGURE.Ariadne.TowerMap.map3,
  SHIGURE.Ariadne.TowerMap.Preserves.defect,
  SHIGURE.Ariadne.TowerMap.Preserves.weight,
  SHIGURE.Ariadne.TowerMap.Preserves.total,
  SHIGURE.Ariadne.TowerMap.Preserves.sum,
  SHIGURE.Ariadne.TowerMap.Preserves.d2,
  SHIGURE.Ariadne.TowerMap.Preserves.path,
  SHIGURE.Ariadne.TowerMap.Preserves.rho,
  SHIGURE.Ariadne.TowerMap.Preserves.delta,
  SHIGURE.Ariadne.TowerMap.Triple,
  SHIGURE.Ariadne.TowerMap.send,
  SHIGURE.Ariadne.TowerMap.Preserves,
  SHIGURE.Ariadne.TowerMap.identity,
  SHIGURE.Ariadne.TowerMap.send_identity,
  SHIGURE.Ariadne.TowerMap.preserves_identity,
  SHIGURE.Ariadne.TowerMap.phi_identity,
  SHIGURE.Ariadne.TowerMap.mem_vertical,
  SHIGURE.Ariadne.TowerMap.vertical,
  SHIGURE.Ariadne.TowerMap.arrow_vertical,
  SHIGURE.Ariadne.TowerMap.phi,
  SHIGURE.Ariadne.TowerMap.send_act,
  SHIGURE.Ariadne.TowerMap.send_id,
  SHIGURE.Ariadne.TowerMap.send_comp,
  SHIGURE.Ariadne.TowerMap.below,
  SHIGURE.Ariadne.TowerMap.projected,
  SHIGURE.Ariadne.TowerMap.Preserves.core,
  SHIGURE.Ariadne.TowerMap.Preserves.base,
  SHIGURE.Ariadne.TowerMap.comparison_iff,
  SHIGURE.Ariadne.TowerMap.test,
  SHIGURE.Ariadne.TowerMap.permitted,
  SHIGURE.Ariadne.TowerMap.scoped1,
  SHIGURE.Ariadne.TowerMap.Preserves.vertex,
  SHIGURE.Ariadne.TowerMap.Preserves.scoped0,
  SHIGURE.Ariadne.TowerMap.Preserves.scoped_d0,
  SHIGURE.Ariadne.TowerMap.Preserves.scoped_d1,
  SHIGURE.Ariadne.TowerMap.Preserves.scoped_d2,
  SHIGURE.Ariadne.TowerMap.Preserves.inc0,
  SHIGURE.Ariadne.TowerMap.inc1,
  SHIGURE.Ariadne.TowerMap.fixed0,
  SHIGURE.Ariadne.TowerMap.fixed1,
  SHIGURE.Ariadne.TowerMap.fixed2,
  SHIGURE.Ariadne.TowerMap.fixed3,
  SHIGURE.Ariadne.TowerMap.Preserves.fixed,
  SHIGURE.Ariadne.TowerMap.Preserves.relative_defect,
  SHIGURE.Ariadne.TowerMap.Preserves.relative_d0,
  SHIGURE.Ariadne.TowerMap.Preserves.relative_d1,
  SHIGURE.Ariadne.TowerMap.Preserves.relative_d2
]

end SHIGURE.AxiomAudit.Part4Tower

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Tower
