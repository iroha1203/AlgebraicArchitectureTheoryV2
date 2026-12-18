import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolCoordinate
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolLine
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPoints
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolRestriction
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolScheme
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolSchemeTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStage
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStageTest

/-! # Kernel audit for the native protocol in Example 13.6 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolScheme

/-- The Example 13.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Protocol.relation,
  SHIGURE.Protocol.relations,
  SHIGURE.Protocol.Coordinate,
  SHIGURE.Protocol.kills_iff,
  SHIGURE.Protocol.algebraPoints,
  SHIGURE.Protocol.algebraPoints_apply,
  SHIGURE.Protocol.line,
  SHIGURE.Protocol.evaluate,
  SHIGURE.Protocol.value,
  SHIGURE.Protocol.value_specOverMap,
  SHIGURE.Protocol.value_natural,
  SHIGURE.Protocol.stepMap,
  SHIGURE.Protocol.step,
  SHIGURE.Protocol.step_value,
  SHIGURE.Protocol.Points,
  SHIGURE.Protocol.offsets,
  SHIGURE.Protocol.arrows,
  SHIGURE.Protocol.translation,
  SHIGURE.Protocol.families,
  SHIGURE.Protocol.family_value,
  SHIGURE.Protocol.changeRing,
  SHIGURE.Protocol.finitePoints,
  SHIGURE.Protocol.finite_natural,
  SHIGURE.Protocol.finite_step,
  SHIGURE.Protocol.projection,
  SHIGURE.Protocol.finite_restrict,
  SHIGURE.Protocol.scheme,
  SHIGURE.Protocol.pointsEquiv,
  SHIGURE.Protocol.points_natural,
  SHIGURE.Protocol.represented,
  SHIGURE.Protocol.arrows_represented,
  SHIGURE.Protocol.pointsEquiv_specOverMap,
  SHIGURE.Protocol.Test.zero_terminal,
  SHIGURE.Protocol.Test.empty_integral,
  SHIGURE.Protocol.Stage,
  SHIGURE.Protocol.terminal,
  SHIGURE.Protocol.drop,
  SHIGURE.Protocol.drop_state,
  SHIGURE.Protocol.transition,
  SHIGURE.Protocol.restrict_terminal,
  SHIGURE.Protocol.Test.finite_alternating,
  SHIGURE.Protocol.Test.misses_zero,
  SHIGURE.Protocol.Test.no_family
]

end SHIGURE.AxiomAudit.Part4ProtocolScheme

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolScheme
