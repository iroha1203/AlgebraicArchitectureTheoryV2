import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RecodeBasis
import Formal.SHIGURE.Part4.Ariadne.RecodeCover
import Formal.SHIGURE.Part4.Ariadne.RecodeData
import Formal.SHIGURE.Part4.Ariadne.RecodeDisplay
import Formal.SHIGURE.Part4.Ariadne.RecodeExample
import Formal.SHIGURE.Part4.Ariadne.RecodeGlobalBasis
import Formal.SHIGURE.Part4.Ariadne.RecodeGlobalSection
import Formal.SHIGURE.Part4.Ariadne.RecodeInput
import Formal.SHIGURE.Part4.Ariadne.RecodeInputLabels
import Formal.SHIGURE.Part4.Ariadne.RecodeInputTest
import Formal.SHIGURE.Part4.Ariadne.RecodeKernel
import Formal.SHIGURE.Part4.Ariadne.RecodeReference
import Formal.SHIGURE.Part4.Ariadne.RecodeReindex
import Formal.SHIGURE.Part4.Ariadne.RecodeRestriction
import Formal.SHIGURE.Part4.Ariadne.RecodeScalar
import Formal.SHIGURE.Part4.Ariadne.RecodeSection
import Formal.SHIGURE.Part4.Ariadne.RecodeShift
import Formal.SHIGURE.Part4.Ariadne.RecodeTest

/-! # Kernel audit for comparison functors in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Recode

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Recode.expand,
  SHIGURE.Ariadne.Recode.inBasis,
  SHIGURE.Ariadne.Recode.expand_change,
  SHIGURE.Ariadne.Recode.coefficients,
  SHIGURE.Ariadne.Recode.localChart,
  SHIGURE.Ariadne.Recode.charts,
  SHIGURE.Ariadne.Recode.Coding,
  SHIGURE.Ariadne.Recode.changeTo,
  SHIGURE.Ariadne.Recode.restore,
  SHIGURE.Ariadne.Recode.trans,
  SHIGURE.Ariadne.Recode.cancel,
  SHIGURE.Ariadne.Recode.natural,
  SHIGURE.Ariadne.Recode.entries,
  SHIGURE.Ariadne.Recode.entries_injective,
  SHIGURE.Ariadne.Recode.decode,
  SHIGURE.Ariadne.Recode.Display,
  SHIGURE.Ariadne.Recode.decoded,
  SHIGURE.Ariadne.ReferenceExample.singleChart,
  SHIGURE.Ariadne.ReferenceExample.oneCopy,
  SHIGURE.Ariadne.ReferenceExample.twoCopies,
  SHIGURE.Ariadne.ReferenceExample.change_detect,
  SHIGURE.Ariadne.Recode.expandAll,
  SHIGURE.Ariadne.Recode.inBases,
  SHIGURE.Ariadne.Recode.expand_all_change,
  SHIGURE.Ariadne.Recode.all_coefficients,
  SHIGURE.Ariadne.Recode.all_sections,
  SHIGURE.Ariadne.Recode.all_labels,
  SHIGURE.Ariadne.Recode.input,
  SHIGURE.Ariadne.Recode.convert,
  SHIGURE.Ariadne.Recode.convert_restore,
  SHIGURE.Ariadne.Recode.convert_trans,
  SHIGURE.Ariadne.Recode.convert_decoded,
  SHIGURE.Ariadne.Recode.pairAt,
  SHIGURE.Ariadne.Recode.convert_pair,
  SHIGURE.Ariadne.Recode.input_candidate,
  SHIGURE.Ariadne.Recode.labelAt,
  SHIGURE.Ariadne.Recode.input_label,
  SHIGURE.Ariadne.Recode.same_label,
  SHIGURE.Ariadne.Recode.convert_label,
  SHIGURE.Ariadne.ReferenceExample.public_change,
  SHIGURE.Ariadne.Recode.convertAt,
  SHIGURE.Ariadne.Recode.read_convert,
  SHIGURE.Ariadne.Recode.convert_repr,
  SHIGURE.Ariadne.Recode.convert_comp,
  SHIGURE.Ariadne.Recode.convert_vertical,
  SHIGURE.Ariadne.Recode.transportAt,
  SHIGURE.Ariadne.Recode.convert_transport,
  SHIGURE.Ariadne.Recode.convert_defect,
  SHIGURE.Ariadne.Recode.reference,
  SHIGURE.Ariadne.Recode.reference_shift,
  SHIGURE.Ariadne.Recode.reference_shift_label,
  SHIGURE.Ariadne.Recode.charts_reference_coord,
  SHIGURE.Ariadne.Recode.charts_reference_candidate,
  SHIGURE.Ariadne.Recode.reference_charts_candidate,
  SHIGURE.Ariadne.Recode.charts_reference_recovery,
  SHIGURE.Ariadne.Recode.charts_reference_constraints,
  SHIGURE.Ariadne.Recode.charts_reference_label,
  SHIGURE.Ariadne.Recode.charts_reference_natural,
  SHIGURE.Ariadne.Recode.chain,
  SHIGURE.Ariadne.Recode.reindex,
  SHIGURE.Ariadne.Recode.reindex_change,
  SHIGURE.Ariadne.Recode.at_member,
  SHIGURE.Ariadne.Recode.cross_candidate,
  SHIGURE.Ariadne.Recode.cross_operation,
  SHIGURE.Ariadne.Recode.cross_vertex,
  SHIGURE.Ariadne.Recode.cross_natural,
  SHIGURE.Ariadne.ReferenceExample.basisOne,
  SHIGURE.Ariadne.ReferenceExample.basisTwo,
  SHIGURE.Ariadne.ReferenceExample.repeat_entry,
  SHIGURE.Ariadne.ReferenceExample.repeat_entry_one,
  SHIGURE.Ariadne.ReferenceExample.repeat_entry_two,
  SHIGURE.Ariadne.ReferenceExample.repeat_internal_zero,
  SHIGURE.Ariadne.Recode.withSection,
  SHIGURE.Ariadne.Recode.change_section_point,
  SHIGURE.Ariadne.Recode.change_section_label,
  SHIGURE.Ariadne.Recode.change_section_restore,
  SHIGURE.Ariadne.Recode.sectionDifference,
  SHIGURE.Ariadne.Recode.sectionDifference_val,
  SHIGURE.Ariadne.Recode.shift_point,
  SHIGURE.Ariadne.ReferenceExample.detour,
  SHIGURE.Ariadne.ReferenceExample.detour_nonzero
]

end SHIGURE.AxiomAudit.Part4Recode

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Recode
