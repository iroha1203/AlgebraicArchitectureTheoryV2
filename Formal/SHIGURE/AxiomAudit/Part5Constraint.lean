import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ConstraintBasis
import Formal.SHIGURE.Part5.Transport.ConstraintClosure
import Formal.SHIGURE.Part5.Transport.ConstraintCoordinates
import Formal.SHIGURE.Part5.Transport.ConstraintDiagram
import Formal.SHIGURE.Part5.Transport.ConstraintDiagramChange
import Formal.SHIGURE.Part5.Transport.ConstraintDomainTest
import Formal.SHIGURE.Part5.Transport.ConstraintDomains
import Formal.SHIGURE.Part5.Transport.ConstraintEdge
import Formal.SHIGURE.Part5.Transport.ConstraintEntries
import Formal.SHIGURE.Part5.Transport.ConstraintEquations
import Formal.SHIGURE.Part5.Transport.ConstraintExecution
import Formal.SHIGURE.Part5.Transport.ConstraintFixed
import Formal.SHIGURE.Part5.Transport.ConstraintFixedTest
import Formal.SHIGURE.Part5.Transport.ConstraintFormula
import Formal.SHIGURE.Part5.Transport.ConstraintInput
import Formal.SHIGURE.Part5.Transport.ConstraintLabel
import Formal.SHIGURE.Part5.Transport.ConstraintLabelProduct
import Formal.SHIGURE.Part5.Transport.ConstraintLedger
import Formal.SHIGURE.Part5.Transport.ConstraintLedgerFixed
import Formal.SHIGURE.Part5.Transport.ConstraintLedgerTest
import Formal.SHIGURE.Part5.Transport.ConstraintLedgerValues
import Formal.SHIGURE.Part5.Transport.ConstraintMatrices
import Formal.SHIGURE.Part5.Transport.ConstraintMeaning
import Formal.SHIGURE.Part5.Transport.ConstraintNormalLabel
import Formal.SHIGURE.Part5.Transport.ConstraintObservationTest
import Formal.SHIGURE.Part5.Transport.ConstraintPinned
import Formal.SHIGURE.Part5.Transport.ConstraintRaw
import Formal.SHIGURE.Part5.Transport.ConstraintRawComparisonTest
import Formal.SHIGURE.Part5.Transport.ConstraintRawGroupoid
import Formal.SHIGURE.Part5.Transport.ConstraintRawReading
import Formal.SHIGURE.Part5.Transport.ConstraintRawRestriction
import Formal.SHIGURE.Part5.Transport.ConstraintRawRules
import Formal.SHIGURE.Part5.Transport.ConstraintRawTest
import Formal.SHIGURE.Part5.Transport.ConstraintReading
import Formal.SHIGURE.Part5.Transport.ConstraintSelect
import Formal.SHIGURE.Part5.Transport.ConstraintSolutionTest
import Formal.SHIGURE.Part5.Transport.ConstraintSolutions
import Formal.SHIGURE.Part5.Transport.ConstraintTest
import Formal.SHIGURE.Part5.Transport.ConstraintTestAgreement
import Formal.SHIGURE.Part5.Transport.ConstraintTested
import Formal.SHIGURE.Part5.Transport.ConstraintValueTest
import Formal.SHIGURE.Part5.Transport.ConstraintValues
import Formal.SHIGURE.Part5.Transport.ConstraintVertex

/-! # 第14章 §14.5　多項式記録の係数変更と解族の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Constraint

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Constraint.Basis,
  SHIGURE.Transport.Constraint.pullBasis,
  SHIGURE.Transport.Constraint.pullBasis_id,
  SHIGURE.Transport.Constraint.pullBasis_comp,
  SHIGURE.Transport.Constraint.pullBasis_mul,
  SHIGURE.Transport.Constraint.pullBasis_one,
  SHIGURE.Transport.Constraint.mapBasis,
  SHIGURE.Transport.Constraint.mapBasis_one,
  SHIGURE.Transport.Constraint.mapBasis_mul,
  SHIGURE.Transport.Constraint.mapBasis_pull,
  SHIGURE.Transport.Constraint.Closed,
  SHIGURE.Transport.Constraint.Invariant,
  SHIGURE.Transport.Constraint.label_symm_map,
  SHIGURE.Transport.Constraint.tested_identity,
  SHIGURE.Transport.Constraint.tested_comp,
  SHIGURE.Transport.Constraint.tested_inverse,
  SHIGURE.Transport.Constraint.Inputs,
  SHIGURE.Transport.Constraint.read,
  SHIGURE.Transport.Constraint.read_map,
  SHIGURE.Transport.Constraint.Observation,
  SHIGURE.Transport.Constraint.output_map,
  SHIGURE.Transport.Constraint.runMap,
  SHIGURE.Transport.Constraint.run,
  SHIGURE.Transport.Constraint.run_generator,
  SHIGURE.Transport.Constraint.move,
  SHIGURE.Transport.Constraint.diagramChange,
  SHIGURE.Transport.Constraint.diagramNatural,
  SHIGURE.Transport.Constraint.Test.valid_vertex,
  SHIGURE.Transport.Constraint.Test.linearSpec,
  SHIGURE.Transport.Constraint.Test.invalid_vertex,
  SHIGURE.Transport.Constraint.vertex,
  SHIGURE.Transport.Constraint.vertex_map,
  SHIGURE.Transport.Constraint.localQ,
  SHIGURE.Transport.Constraint.admissible,
  SHIGURE.Transport.Constraint.checked,
  SHIGURE.Transport.Constraint.preserves,
  SHIGURE.Transport.Constraint.edgeIso,
  SHIGURE.Transport.Constraint.edgeIso_hom_left,
  SHIGURE.Transport.Constraint.edgeIso_hom_right,
  SHIGURE.Transport.Constraint.change,
  SHIGURE.Transport.Constraint.change_record,
  SHIGURE.Transport.Constraint.change_coordinate,
  SHIGURE.Transport.Constraint.assemble,
  SHIGURE.Transport.Constraint.assemble_eq,
  SHIGURE.Transport.Constraint.MatrixSlot,
  SHIGURE.Transport.Constraint.RawSlot,
  SHIGURE.Transport.Constraint.Slot,
  SHIGURE.Transport.Constraint.Equations,
  SHIGURE.Transport.Constraint.rawValues,
  SHIGURE.Transport.Constraint.matrixValues,
  SHIGURE.Transport.Constraint.assign,
  SHIGURE.Transport.Constraint.assign_map,
  SHIGURE.Transport.Constraint.matchesAll,
  SHIGURE.Transport.Constraint.matchesAll_map,
  SHIGURE.Transport.Constraint.Native,
  SHIGURE.Transport.Constraint.nativeGroupoid,
  SHIGURE.Transport.Constraint.diagram,
  SHIGURE.Transport.Constraint.diagramIso,
  SHIGURE.Transport.Constraint.diagrams,
  SHIGURE.Transport.Constraint.project,
  SHIGURE.Transport.Constraint.WithFixed,
  SHIGURE.Transport.Constraint.partialIso,
  SHIGURE.Transport.Constraint.fixedSolutions,
  SHIGURE.Transport.Constraint.fixed_iso,
  SHIGURE.Transport.Constraint.Test.chosen,
  SHIGURE.Transport.Constraint.Test.chosenSolution,
  SHIGURE.Transport.Constraint.Test.chosenModTwo,
  SHIGURE.Transport.Constraint.leaf,
  SHIGURE.Transport.Constraint.formula,
  SHIGURE.Transport.Constraint.formula_eval,
  SHIGURE.Transport.Constraint.respects,
  SHIGURE.Transport.Constraint.Input,
  SHIGURE.Transport.Constraint.data,
  SHIGURE.Transport.Constraint.Record,
  SHIGURE.Transport.Constraint.records,
  SHIGURE.Transport.Constraint.presentation,
  SHIGURE.Transport.Constraint.Label,
  SHIGURE.Transport.Constraint.Label.identity,
  SHIGURE.Transport.Constraint.Label.trans,
  SHIGURE.Transport.Constraint.Label.symm,
  SHIGURE.Transport.Constraint.Label.identity_trans,
  SHIGURE.Transport.Constraint.Label.trans_identity,
  SHIGURE.Transport.Constraint.Label.trans_assoc,
  SHIGURE.Transport.Constraint.Label.symm_trans,
  SHIGURE.Transport.Constraint.Label.trans_symm,
  SHIGURE.Transport.Constraint.Label.map,
  SHIGURE.Transport.Constraint.Label.map_identity,
  SHIGURE.Transport.Constraint.Label.map_trans,
  SHIGURE.Transport.Constraint.normalLabel_id,
  SHIGURE.Transport.Constraint.normalLabel_comp,
  SHIGURE.Transport.Constraint.normalLabel_inv,
  SHIGURE.Transport.Constraint.Ledger.residuals,
  SHIGURE.Transport.Constraint.Ledger.admissible_iff_residuals_eq_zero,
  SHIGURE.Transport.Constraint.Ledger.residuals_map,
  SHIGURE.Transport.Constraint.Ledger.mapCoefficients,
  SHIGURE.Transport.Constraint.Ledger.mapCoefficients_apply,
  SHIGURE.Transport.Constraint.Ledger.mapCoefficients_id,
  SHIGURE.Transport.Constraint.Ledger.mapCoefficients_comp,
  SHIGURE.Transport.Constraint.Ledger.mapSemantic,
  SHIGURE.Transport.Constraint.Ledger.mapSemantic_ledgerLinearEquiv,
  SHIGURE.Transport.Constraint.Ledger.mapSemantic_id,
  SHIGURE.Transport.Constraint.Ledger.mapSemantic_comp,
  SHIGURE.Transport.Constraint.Ledger.mapSemantic_read,
  SHIGURE.Transport.Constraint.Ledger.mapSemantic_step,
  SHIGURE.Transport.Constraint.Ledger.Fixed,
  SHIGURE.Transport.Constraint.Ledger.split,
  SHIGURE.Transport.Constraint.Ledger.evaluation,
  SHIGURE.Transport.Constraint.Ledger.evaluation_split,
  SHIGURE.Transport.Constraint.Ledger.split_evaluation,
  SHIGURE.Transport.Constraint.Ledger.evaluationEquiv,
  SHIGURE.Transport.Constraint.Ledger.mapFixed,
  SHIGURE.Transport.Constraint.Ledger.evaluation_mapFixed,
  SHIGURE.Transport.Constraint.Ledger.mapFixed_split,
  SHIGURE.Transport.Constraint.Ledger.mapSemantic_split,
  SHIGURE.Transport.Constraint.Ledger.V,
  SHIGURE.Transport.Constraint.Ledger.evaluation_split_mem_V_iff,
  SHIGURE.Transport.Constraint.Ledger.evaluation_mem_V_iff_apply,
  SHIGURE.Transport.Constraint.Ledger.map_mem_V,
  SHIGURE.Transport.Constraint.Ledger.Conditional,
  SHIGURE.Transport.Constraint.Ledger.mapConditional,
  SHIGURE.Transport.Constraint.Ledger.evaluation_mapConditional,
  SHIGURE.Transport.Constraint.Ledger.mapConditional_data,
  SHIGURE.Transport.Constraint.Ledger.mapConditional_id,
  SHIGURE.Transport.Constraint.Ledger.mapConditional_comp,
  SHIGURE.Transport.Constraint.Ledger.modTwo_preserves,
  SHIGURE.Transport.Constraint.Ledger.modTwo_not_reflects,
  SHIGURE.Transport.Constraint.Ledger.outputs,
  SHIGURE.Transport.Constraint.Ledger.region,
  SHIGURE.Transport.Constraint.Ledger.evaluate_outputs,
  SHIGURE.Transport.Constraint.Ledger.locus_iff,
  SHIGURE.Transport.Constraint.Ledger.mapConditional_values,
  SHIGURE.Transport.Constraint.comparison_matrices,
  SHIGURE.Transport.Constraint.comparison_entry,
  SHIGURE.Transport.Constraint.Admitted,
  SHIGURE.Transport.Constraint.forget,
  SHIGURE.Transport.Constraint.meaning,
  SHIGURE.Transport.Constraint.endpoints,
  SHIGURE.Transport.Constraint.normalLabel,
  SHIGURE.Transport.Constraint.normalLabel_injective,
  SHIGURE.Transport.Constraint.normalLabel_change,
  SHIGURE.Transport.Constraint.Test.mixed,
  SHIGURE.Transport.Constraint.Test.signs,
  SHIGURE.Transport.Constraint.Test.signArrow,
  SHIGURE.Transport.Constraint.Test.varying,
  SHIGURE.Transport.Constraint.Test.varying_not_fixed,
  SHIGURE.Transport.Constraint.pinned,
  SHIGURE.Transport.Constraint.pinned_iff,
  SHIGURE.Transport.Constraint.pinned_closed,
  SHIGURE.Transport.Constraint.pinned_invariant,
  SHIGURE.Transport.Constraint.Raw,
  SHIGURE.Transport.Constraint.valid,
  SHIGURE.Transport.Constraint.normal,
  SHIGURE.Transport.Constraint.rawMap,
  SHIGURE.Transport.Constraint.normal_change,
  SHIGURE.Transport.Constraint.valid_map,
  SHIGURE.Transport.Constraint.Test.doubled_identity,
  SHIGURE.Transport.Constraint.Test.doubled_mismatch,
  SHIGURE.Transport.Constraint.Test.unrestricted_not_invariant,
  SHIGURE.Transport.Constraint.Test.impossible_not_closed,
  SHIGURE.Transport.Constraint.Test.doubled_identity_mod_two,
  SHIGURE.Transport.Constraint.Test.doubled_tested,
  SHIGURE.Transport.Constraint.Test.doubled_not_tested,
  SHIGURE.Transport.Constraint.Test.restricted_reduction,
  SHIGURE.Transport.Constraint.rawGroupoid,
  SHIGURE.Transport.Constraint.rawFunctor,
  SHIGURE.Transport.Constraint.rawRules,
  SHIGURE.Transport.Constraint.rawReading,
  SHIGURE.Transport.Constraint.rawReading_raw,
  SHIGURE.Transport.Constraint.admitted_normal,
  SHIGURE.Transport.Constraint.admitted_normal_map,
  SHIGURE.Transport.Constraint.admitted_unique,
  SHIGURE.Transport.Constraint.expand,
  SHIGURE.Transport.Constraint.expand_change,
  SHIGURE.Transport.Constraint.rawData,
  SHIGURE.Transport.Constraint.rawChange,
  SHIGURE.Transport.Constraint.rawQ,
  SHIGURE.Transport.Constraint.raw_preserves,
  SHIGURE.Transport.Constraint.Test.original,
  SHIGURE.Transport.Constraint.Test.valid_original,
  SHIGURE.Transport.Constraint.Test.doubled,
  SHIGURE.Transport.Constraint.Test.invalid_doubled,
  SHIGURE.Transport.Constraint.Test.doubled_mod_two,
  SHIGURE.Transport.Constraint.rules,
  SHIGURE.Transport.Constraint.send,
  SHIGURE.Transport.Constraint.comparisons,
  SHIGURE.Transport.Constraint.reading,
  SHIGURE.Transport.Constraint.realize,
  SHIGURE.Transport.Constraint.realizeIso,
  SHIGURE.Transport.Constraint.all,
  SHIGURE.Transport.Constraint.allIso,
  SHIGURE.Transport.Constraint.select,
  SHIGURE.Transport.Constraint.selectIso,
  SHIGURE.Transport.Constraint.Test.exampleRecord,
  SHIGURE.Transport.Constraint.Test.candidate,
  SHIGURE.Transport.Constraint.Test.anchor,
  SHIGURE.Transport.Constraint.Test.measured,
  SHIGURE.Transport.Constraint.Test.witness,
  SHIGURE.Transport.Constraint.Test.reduce,
  SHIGURE.Transport.Constraint.Test.reduced_value,
  SHIGURE.Transport.Constraint.Sol,
  SHIGURE.Transport.Constraint.solutions,
  SHIGURE.Transport.Constraint.solutions_obj,
  SHIGURE.Transport.Constraint.solutions_map,
  SHIGURE.Transport.Constraint.single,
  SHIGURE.Transport.Constraint.Test.problem,
  SHIGURE.Transport.Constraint.Test.good,
  SHIGURE.Transport.Constraint.Test.bad,
  SHIGURE.Transport.Constraint.Test.transport,
  SHIGURE.Transport.Constraint.tested_of_matches,
  SHIGURE.Transport.Constraint.matches_of_tested,
  SHIGURE.Transport.Constraint.tested,
  SHIGURE.Transport.Constraint.tested_invariant,
  SHIGURE.Transport.Constraint.label_id,
  SHIGURE.Transport.Constraint.tested_normal,
  SHIGURE.Transport.Constraint.tested_iff,
  SHIGURE.Transport.Constraint.tested_map,
  SHIGURE.Transport.Constraint.Test.parameter,
  SHIGURE.Transport.Constraint.Test.input,
  SHIGURE.Transport.Constraint.Test.parameter_eq,
  SHIGURE.Transport.Constraint.Test.testRead,
  SHIGURE.Transport.Constraint.Test.condition,
  SHIGURE.Transport.Constraint.Test.accepted,
  SHIGURE.Transport.Constraint.Test.nonunit,
  SHIGURE.Transport.Constraint.Test.unequal,
  SHIGURE.Transport.Constraint.values,
  SHIGURE.Transport.Constraint.evaluate,
  SHIGURE.Transport.Constraint.evaluate_map,
  SHIGURE.Transport.Constraint.Region,
  SHIGURE.Transport.Constraint.Region.locus,
  SHIGURE.Transport.Constraint.Region.maps,
  SHIGURE.Transport.Constraint.values_comp,
  SHIGURE.Transport.Constraint.vertex_naturality,
  SHIGURE.Transport.Constraint.left_eq,
  SHIGURE.Transport.Constraint.edge_left,
  SHIGURE.Transport.Constraint.right_eq,
  SHIGURE.Transport.Constraint.edge_right,
  SHIGURE.Transport.Constraint.edge_square
]

end SHIGURE.AxiomAudit.Part5Constraint

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Constraint
