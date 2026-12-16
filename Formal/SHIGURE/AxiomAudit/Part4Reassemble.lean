import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ReassembleCoordinates
import Formal.SHIGURE.Part4.Ariadne.ReassembleData
import Formal.SHIGURE.Part4.Ariadne.ReassembleEquivalence
import Formal.SHIGURE.Part4.Ariadne.ReassembleExample
import Formal.SHIGURE.Part4.Ariadne.ReassembleFull
import Formal.SHIGURE.Part4.Ariadne.ReassembleMaps
import Formal.SHIGURE.Part4.Ariadne.ReassembleObjects
import Formal.SHIGURE.Part4.Ariadne.ReassembleRegion
import Formal.SHIGURE.Part4.Ariadne.ReassembleScope
import Formal.SHIGURE.Part4.Ariadne.ReassembleTest

/-! # Kernel audit for assembly functors in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Reassemble

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Reassemble.internal_entry,
  SHIGURE.Ariadne.Reassemble.assembled_label,
  SHIGURE.Ariadne.Reassemble.internal_action,
  SHIGURE.Ariadne.Reassemble.separate_get,
  SHIGURE.Ariadne.Reassemble.assembled_restrict,
  SHIGURE.Ariadne.Reassemble.assembled_candidate,
  SHIGURE.Ariadne.Reassemble.parent,
  SHIGURE.Ariadne.Reassemble.child,
  SHIGURE.Ariadne.Reassemble.get_child,
  SHIGURE.Ariadne.Reassemble.child_value,
  SHIGURE.Ariadne.Reassemble.family,
  SHIGURE.Ariadne.Reassemble.children,
  SHIGURE.Ariadne.Reassemble.familyCoding,
  SHIGURE.Ariadne.Reassemble.assemble,
  SHIGURE.Ariadne.Reassemble.separate,
  SHIGURE.Ariadne.Reassemble.assemble_separate,
  SHIGURE.Ariadne.Reassemble.separate_assemble,
  SHIGURE.Ariadne.Reassemble.assemble_restore,
  SHIGURE.Ariadne.Reassemble.children_assemble,
  SHIGURE.Ariadne.Reassemble.children_point,
  SHIGURE.Ariadne.ReferenceExample.exposedChart,
  SHIGURE.Ariadne.ReferenceExample.exposed_union,
  SHIGURE.Ariadne.ReferenceExample.now_internal,
  SHIGURE.Ariadne.ReferenceExample.privatePlan,
  SHIGURE.Ariadne.ReferenceExample.exposed_detect,
  SHIGURE.Ariadne.Reassemble.detect_scoped,
  SHIGURE.Ariadne.Reassemble.full,
  SHIGURE.Ariadne.Reassemble.children_fullyFaithful,
  SHIGURE.Ariadne.Reassemble.children_bijective,
  SHIGURE.Ariadne.Reassemble.regionChart,
  SHIGURE.Ariadne.Reassemble.parts,
  SHIGURE.Ariadne.Reassemble.parts_external,
  SHIGURE.Ariadne.Reassemble.generated,
  SHIGURE.Ariadne.Reassemble.separate_natural,
  SHIGURE.Ariadne.Reassemble.assemble_natural,
  SHIGURE.Ariadne.ReferenceExample.joinedPoint,
  SHIGURE.Ariadne.ReferenceExample.assembled_hidden,
  SHIGURE.Ariadne.ReferenceExample.internalized_distinct
]

end SHIGURE.AxiomAudit.Part4Reassemble

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Reassemble
