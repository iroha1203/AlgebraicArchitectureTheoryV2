import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RuleRecordData
import Formal.SHIGURE.Part4.Ariadne.RuleRecordExample
import Formal.SHIGURE.Part4.Ariadne.RuleRecordGroupoid
import Formal.SHIGURE.Part4.Ariadne.RuleRecordInvariant
import Formal.SHIGURE.Part4.Ariadne.RuleRecordPinned
import Formal.SHIGURE.Part4.Ariadne.RuleRecordPresentation
import Formal.SHIGURE.Part4.Ariadne.RuleRecordRules
import Formal.SHIGURE.Part4.Ariadne.RuleRecordTest
import Formal.SHIGURE.Part4.Ariadne.RuleRecordTransport

/-! # Kernel audit for the admissible action rules of Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4RuleRecord

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ActionRule.Record,
  SHIGURE.Ariadne.ActionRule.Comparison,
  SHIGURE.Ariadne.ActionRule.Comparison.ext,
  SHIGURE.Ariadne.ActionRule.Comparison.identity,
  SHIGURE.Ariadne.ActionRule.Comparison.compose,
  SHIGURE.Ariadne.ReferenceExample.rawIdentity,
  SHIGURE.Ariadne.ReferenceExample.accepted,
  SHIGURE.Ariadne.ReferenceExample.rawConstant,
  SHIGURE.Ariadne.ReferenceExample.rejected_constant,
  SHIGURE.Ariadne.ReferenceExample.labeled,
  SHIGURE.Ariadne.ActionRule.Comparison.reverse,
  SHIGURE.Ariadne.ActionRule.Comparison.compose_reverse,
  SHIGURE.Ariadne.ActionRule.Comparison.reverse_compose,
  SHIGURE.Ariadne.ActionRule.recordGroupoid,
  SHIGURE.Ariadne.ActionRule.Comparison.allowed,
  SHIGURE.Ariadne.ActionRule.invariant,
  SHIGURE.Ariadne.ActionRule.accepted,
  SHIGURE.Ariadne.ActionRule.comparisonEquiv,
  SHIGURE.Ariadne.ActionRule.targetIso,
  SHIGURE.Ariadne.ActionRule.state_square,
  SHIGURE.Ariadne.ActionRule.Comparison.app_fixed,
  SHIGURE.Ariadne.ActionRule.Comparison.pinned,
  SHIGURE.Ariadne.ActionRule.Comparison.reference_of_allowed,
  SHIGURE.Ariadne.ActionRule.Comparison.pointedEquiv,
  SHIGURE.Ariadne.ActionRule.wordComparison,
  SHIGURE.Ariadne.ActionRule.presentation,
  SHIGURE.Ariadne.ActionRule.relation_iff,
  SHIGURE.Ariadne.ActionRule.relations,
  SHIGURE.Ariadne.ActionRule.evaluate,
  SHIGURE.Ariadne.ActionRule.expression,
  SHIGURE.Ariadne.ActionRule.expression_evaluates,
  SHIGURE.Ariadne.ActionRule.candidate,
  SHIGURE.Ariadne.ActionRule.eval_candidate,
  SHIGURE.Ariadne.ActionRule.toSyntax,
  SHIGURE.Ariadne.ActionRule.evaluate_toSyntax,
  SHIGURE.Ariadne.ActionRule.toSyntax_evaluate,
  SHIGURE.Ariadne.ActionRule.shape,
  SHIGURE.Ariadne.ActionRule.rules,
  SHIGURE.Ariadne.ActionRule.admissible,
  SHIGURE.Ariadne.ActionRule.output,
  SHIGURE.Ariadne.ActionRule.Adm,
  SHIGURE.Ariadne.ActionRule.sound,
  SHIGURE.Ariadne.ReferenceExample.admissibleShift,
  SHIGURE.Ariadne.ReferenceExample.admissibleShift_ne,
  SHIGURE.Ariadne.ReferenceExample.no_comparison,
  SHIGURE.Ariadne.ReferenceExample.eval_label,
  SHIGURE.Ariadne.ActionRule.Comparison.equivariant,
  SHIGURE.Ariadne.ActionRule.Comparison.run_square,
  SHIGURE.Ariadne.ActionRule.Comparison.laws
]

end SHIGURE.AxiomAudit.Part4RuleRecord

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4RuleRecord
