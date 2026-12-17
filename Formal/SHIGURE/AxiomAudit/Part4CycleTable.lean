import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CycleTableCounts
import Formal.SHIGURE.Part4.Ariadne.CycleTableGroups
import Formal.SHIGURE.Part4.Ariadne.CycleTableObjects
import Formal.SHIGURE.Part4.Ariadne.CycleTableShear
import Formal.SHIGURE.Part4.Ariadne.CycleTableStraight

/-! # Kernel audit for the two global counts of Example 11.16 -/

namespace SHIGURE.AxiomAudit.Part4CycleTable

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.RoundTrip.columns,
  SHIGURE.Ariadne.RoundTrip.emptyClass,
  SHIGURE.Ariadne.RoundTrip.class_counts,
  SHIGURE.Ariadne.RoundTrip.cycle_table,
  SHIGURE.Ariadne.RoundTrip.shearAut,
  SHIGURE.Ariadne.RoundTrip.straightAut,
  SHIGURE.Ariadne.RoundTrip.plane_card,
  SHIGURE.Ariadne.RoundTrip.nonePairs,
  SHIGURE.Ariadne.RoundTrip.leftPairs,
  SHIGURE.Ariadne.RoundTrip.rightPairs,
  SHIGURE.Ariadne.RoundTrip.allPairs,
  SHIGURE.Ariadne.RoundTrip.object_counts,
  SHIGURE.Ariadne.RoundTrip.shear_change,
  SHIGURE.Ariadne.RoundTrip.shear_kernel,
  SHIGURE.Ariadne.RoundTrip.shear_range,
  SHIGURE.Ariadne.RoundTrip.shearFixed,
  SHIGURE.Ariadne.RoundTrip.shearClasses,
  SHIGURE.Ariadne.RoundTrip.shear_project,
  SHIGURE.Ariadne.RoundTrip.straight_change,
  SHIGURE.Ariadne.RoundTrip.straight_kernel,
  SHIGURE.Ariadne.RoundTrip.straight_range,
  SHIGURE.Ariadne.RoundTrip.straightFixed,
  SHIGURE.Ariadne.RoundTrip.straightClasses,
  SHIGURE.Ariadne.RoundTrip.straight_project
]

end SHIGURE.AxiomAudit.Part4CycleTable

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CycleTable
