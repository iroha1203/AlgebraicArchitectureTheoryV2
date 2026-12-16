import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ClassifyAction
import Formal.SHIGURE.Part4.Ariadne.ClassifyAutomorphisms
import Formal.SHIGURE.Part4.Ariadne.ClassifyComponents
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference
import Formal.SHIGURE.Part4.Ariadne.ClassifyExample
import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups
import Formal.SHIGURE.Part4.Ariadne.ClassifyNative
import Formal.SHIGURE.Part4.Ariadne.ClassifyNativeZero
import Formal.SHIGURE.Part4.Ariadne.ClassifyNaturality
import Formal.SHIGURE.Part4.Ariadne.ClassifyObstruction
import Formal.SHIGURE.Part4.Ariadne.ClassifyQuotient
import Formal.SHIGURE.Part4.Ariadne.ClassifyRelax
import Formal.SHIGURE.Part4.Ariadne.ClassifyTorsor

/-! # Kernel audit for classification by scoped cohomology in Theorem 11.5 -/

namespace SHIGURE.AxiomAudit.Part4Classify

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Repair.addCycle_coord,
  SHIGURE.Ariadne.Repair.addCycle_difference,
  SHIGURE.Ariadne.Repair.difference_add,
  SHIGURE.Ariadne.Repair.addCycle_zero,
  SHIGURE.Ariadne.Repair.addCycle_add,
  SHIGURE.Ariadne.Repair.based,
  SHIGURE.Ariadne.Repair.based_class,
  SHIGURE.Ariadne.Repair.based_symm,
  SHIGURE.Ariadne.Repair.torsor_action,
  SHIGURE.Ariadne.Repair.torsor_difference,
  SHIGURE.Ariadne.Layout.fixedH0_mem_C0,
  SHIGURE.Ariadne.Layout.h0EquivFixed,
  SHIGURE.Ariadne.Layout.incH0,
  SHIGURE.Ariadne.Layout.incH0_val,
  SHIGURE.Ariadne.Layout.h0EquivFixed_incH0,
  SHIGURE.Ariadne.Repair.autH0Equiv,
  SHIGURE.Ariadne.Repair.autH0Equiv_app,
  SHIGURE.Ariadne.Repair.autH0Equiv_symm_app,
  SHIGURE.Ariadne.Repair.autH0Equiv_mapAut,
  SHIGURE.Ariadne.Repair.addCycle,
  SHIGURE.Ariadne.Repair.difference_addCycle,
  SHIGURE.Ariadne.Components.diff,
  SHIGURE.Ariadne.Components.diff_component,
  SHIGURE.Ariadne.Components.diff_add,
  SHIGURE.Ariadne.Components.diff_zero_iff,
  SHIGURE.Ariadne.Components.diff_bijective,
  SHIGURE.Ariadne.Components,
  SHIGURE.Ariadne.Repair.component,
  SHIGURE.Ariadne.Repair.difference,
  SHIGURE.Ariadne.Repair.gap,
  SHIGURE.Ariadne.Repair.gap_add,
  SHIGURE.Ariadne.Repair.gap_zero_iff,
  SHIGURE.Ariadne.Repair.component_eq,
  SHIGURE.Ariadne.ReferenceExample.obstructed,
  SHIGURE.Ariadne.ReferenceExample.unobstructed,
  SHIGURE.Ariadne.Layout.fixedH0,
  SHIGURE.Ariadne.Layout.H0,
  SHIGURE.Ariadne.Layout.mem_H0,
  SHIGURE.Ariadne.Layout.mem_fixedH0,
  SHIGURE.Ariadne.Layout.Z1,
  SHIGURE.Ariadne.Layout.Z2,
  SHIGURE.Ariadne.Layout.H1,
  SHIGURE.Ariadne.Layout.H2,
  SHIGURE.Ariadne.Layout.class1,
  SHIGURE.Ariadne.Layout.class2,
  SHIGURE.Ariadne.Layout.class1_zero_iff,
  SHIGURE.Ariadne.Layout.class2_zero_iff,
  SHIGURE.Ariadne.Layout.cycle,
  SHIGURE.Ariadne.Layout.obstruction,
  SHIGURE.Ariadne.Layout.cycle_val,
  SHIGURE.Ariadne.Layout.obstruction_eq,
  SHIGURE.Ariadne.Four.lowerCycles,
  SHIGURE.Ariadne.Four.raised_square,
  SHIGURE.Ariadne.Four.lowerCycles_map_range,
  SHIGURE.Ariadne.Four.lowerCohomology,
  SHIGURE.Ariadne.Four.homologyIsoSegment,
  SHIGURE.Ariadne.Four.firstCohomologyEquiv,
  SHIGURE.Ariadne.Four.secondCohomologyEquiv,
  SHIGURE.Ariadne.Layout.homologyOneEquiv,
  SHIGURE.Ariadne.Layout.homologyTwoEquiv,
  SHIGURE.Ariadne.Four.zeroCohomologyEquiv,
  SHIGURE.Ariadne.Layout.homologyZeroEquiv,
  SHIGURE.Ariadne.Layout.fixedZeroEquiv,
  SHIGURE.Ariadne.Components.relax,
  SHIGURE.Ariadne.Components.relax_component,
  SHIGURE.Ariadne.Components.diff_relax,
  SHIGURE.Ariadne.Components.relax_shift,
  SHIGURE.Ariadne.Components.relax_refl,
  SHIGURE.Ariadne.Components.relax_trans,
  SHIGURE.Ariadne.Layout.solution_iff,
  SHIGURE.Ariadne.Layout.repair_iff,
  SHIGURE.Ariadne.Cohomology.intoCycles,
  SHIGURE.Ariadne.Cohomology.GroupAt,
  SHIGURE.Ariadne.Cohomology.cls,
  SHIGURE.Ariadne.Cohomology.onto,
  SHIGURE.Ariadne.Cohomology.zero_iff,
  SHIGURE.Ariadne.Cohomology.eq_iff,
  SHIGURE.Ariadne.Layout.incZ1,
  SHIGURE.Ariadne.Layout.incZ1_val,
  SHIGURE.Ariadne.Layout.incZ1_refl,
  SHIGURE.Ariadne.Layout.incZ1_trans,
  SHIGURE.Ariadne.Layout.incH1,
  SHIGURE.Ariadne.Layout.incH2,
  SHIGURE.Ariadne.Layout.incH1_class1,
  SHIGURE.Ariadne.Layout.incH2_class2,
  SHIGURE.Ariadne.Layout.incH2_obstruction,
  SHIGURE.Ariadne.Layout.incH1_refl,
  SHIGURE.Ariadne.Layout.incH1_trans,
  SHIGURE.Ariadne.Layout.incH2_refl,
  SHIGURE.Ariadne.Layout.incH2_trans,
  SHIGURE.Ariadne.Components.shift,
  SHIGURE.Ariadne.Components.diff_shift,
  SHIGURE.Ariadne.Components.shift_diff,
  SHIGURE.Ariadne.Components.shift_component,
  SHIGURE.Ariadne.Components.torsor
]

end SHIGURE.AxiomAudit.Part4Classify

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Classify
