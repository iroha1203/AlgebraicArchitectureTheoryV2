import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolAction
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolKernel
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolLocal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolMarked
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolMarkedTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOpens
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOrigins
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolSections
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolSheaf

/-! # Kernel audit for the represented torsor in Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolTorsor

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Protocol.act,
  SHIGURE.Protocol.read_act,
  SHIGURE.Protocol.act_add,
  SHIGURE.Protocol.act_zero,
  SHIGURE.Protocol.unique_translation,
  SHIGURE.Protocol.act_natural,
  SHIGURE.Protocol.Sections.groups,
  SHIGURE.Protocol.Sections.kernel_sheaf,
  SHIGURE.Protocol.Sections.asLifts,
  SHIGURE.Protocol.Sections.asLifts_cut,
  SHIGURE.Protocol.Y,
  SHIGURE.Protocol.read,
  SHIGURE.Protocol.read_cut,
  SHIGURE.Protocol.chart,
  SHIGURE.Protocol.chart_natural,
  SHIGURE.Protocol.translates,
  SHIGURE.Protocol.comparison,
  SHIGURE.Protocol.marked_class,
  SHIGURE.Protocol.Test.local_only,
  SHIGURE.Protocol.Test.distinct_points,
  SHIGURE.Protocol.Sections.Gamma,
  SHIGURE.Protocol.Sections.group_gluing,
  SHIGURE.Protocol.Sections.solution_gluing,
  SHIGURE.Protocol.Sections.coordinates,
  SHIGURE.Protocol.Sections.agrees,
  SHIGURE.Protocol.leftPoint,
  SHIGURE.Protocol.rightPoint,
  SHIGURE.Protocol.origin,
  SHIGURE.Protocol.covered,
  SHIGURE.Protocol.cocycle,
  SHIGURE.Protocol.cocycle_eq,
  SHIGURE.Protocol.Sections.Datum,
  SHIGURE.Protocol.Sections.zero,
  SHIGURE.Protocol.Sections.prescribed,
  SHIGURE.Protocol.Sections.Fiber,
  SHIGURE.Protocol.Sections.cut,
  SHIGURE.Protocol.Sections.sections,
  SHIGURE.Protocol.Sections.isSheaf
]

end SHIGURE.AxiomAudit.Part4ProtocolTorsor

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolTorsor
