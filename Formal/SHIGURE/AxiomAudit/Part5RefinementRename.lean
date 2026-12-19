import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.OrderedFormula
import Formal.SHIGURE.Part5.Diagnostics.OrderedInputs
import Formal.SHIGURE.Part5.Diagnostics.OrderedMate
import Formal.SHIGURE.Part5.Diagnostics.OrderedMateCompare
import Formal.SHIGURE.Part5.Diagnostics.OrderedMoveCompare
import Formal.SHIGURE.Part5.Diagnostics.OrderedMoveInput
import Formal.SHIGURE.Part5.Diagnostics.OrderedMovePair
import Formal.SHIGURE.Part5.Diagnostics.OrderedRange
import Formal.SHIGURE.Part5.Diagnostics.OrderedRecord
import Formal.SHIGURE.Part5.Diagnostics.OrderedRecordCover
import Formal.SHIGURE.Part5.Diagnostics.OrderedRename
import Formal.SHIGURE.Part5.Diagnostics.OrderedRetained
import Formal.SHIGURE.Part5.Diagnostics.OrderedRowData
import Formal.SHIGURE.Part5.Diagnostics.OrderedRowExample
import Formal.SHIGURE.Part5.Diagnostics.OrderedRowLaw
import Formal.SHIGURE.Part5.Diagnostics.OrderedRows
import Formal.SHIGURE.Part5.Diagnostics.OrderedRowsCompare
import Formal.SHIGURE.Part5.Diagnostics.OrderedRowsMate
import Formal.SHIGURE.Part5.Diagnostics.OrderedSlot
import Formal.SHIGURE.Part5.Diagnostics.OrderedSlotEval
import Formal.SHIGURE.Part5.Diagnostics.OrderedSlotsCompare
import Formal.SHIGURE.Part5.Diagnostics.OrderedSlotsExample
import Formal.SHIGURE.Part5.Diagnostics.OrderedTuple
import Formal.SHIGURE.Part5.Diagnostics.OrderedTupleCompare
import Formal.SHIGURE.Part5.Diagnostics.OrderedTupleExample
import Formal.SHIGURE.Part5.Diagnostics.OrderedTupleSupport
import Formal.SHIGURE.Part5.Diagnostics.OrderedWitness

/-! # 構成16.2a の完全な名前替えと原始記録の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5RefinementRename

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Refinement.move_formulaSupport,
  SHIGURE.Diagnostic.Refinement.inputsEquiv,
  SHIGURE.Diagnostic.Refinement.inputsEquiv_apply,
  SHIGURE.Diagnostic.Refinement.inputsEquiv_symm_apply,
  SHIGURE.Diagnostic.Refinement.law_side_iff,
  SHIGURE.Diagnostic.Refinement.named_law_side_iff,
  SHIGURE.Diagnostic.Refinement.move_sorts,
  SHIGURE.Diagnostic.Refinement.mateTotal,
  SHIGURE.Diagnostic.Refinement.mateTotal_hom,
  SHIGURE.Diagnostic.Refinement.mateTotal_paths,
  SHIGURE.Diagnostic.Refinement.mateTotal_facts,
  SHIGURE.Diagnostic.Refinement.mateTotal_observe,
  SHIGURE.Diagnostic.Refinement.mateTotal_bits,
  SHIGURE.Diagnostic.Refinement.mate_compare,
  SHIGURE.Diagnostic.Refinement.comparison_heq,
  SHIGURE.Diagnostic.Refinement.move_compare,
  SHIGURE.Diagnostic.Refinement.input_ext,
  SHIGURE.Diagnostic.Refinement.move_input,
  SHIGURE.Diagnostic.Refinement.move_comparePair,
  SHIGURE.Diagnostic.Refinement.move_raw,
  SHIGURE.Diagnostic.Refinement.readEquiv,
  SHIGURE.Diagnostic.Refinement.readEquiv_apply,
  SHIGURE.Diagnostic.Refinement.readEquiv_symm_apply,
  SHIGURE.Diagnostic.Refinement.readEquiv_project,
  SHIGURE.Diagnostic.Refinement.move_project_pair,
  SHIGURE.Diagnostic.Refinement.Concrete.test,
  SHIGURE.Diagnostic.Refinement.Concrete.presentation,
  SHIGURE.Diagnostic.Refinement.Concrete.lang,
  SHIGURE.Diagnostic.Refinement.Concrete.origin,
  SHIGURE.Diagnostic.Refinement.Concrete.entry,
  SHIGURE.Diagnostic.Refinement.Concrete.record,
  SHIGURE.Diagnostic.Refinement.Concrete.relation,
  SHIGURE.Diagnostic.Refinement.Concrete.partialFact,
  SHIGURE.Diagnostic.Refinement.Concrete.witness,
  SHIGURE.Diagnostic.Refinement.Concrete.fails,
  SHIGURE.Diagnostic.Refinement.Concrete.moved,
  SHIGURE.Diagnostic.Refinement.Concrete.data,
  SHIGURE.Diagnostic.Refinement.Concrete.refs,
  SHIGURE.Diagnostic.Refinement.Concrete.rawValue,
  SHIGURE.Diagnostic.Refinement.Concrete.fine,
  SHIGURE.Diagnostic.Refinement.Concrete.coarse,
  SHIGURE.Diagnostic.Refinement.Concrete.distinguishes,
  SHIGURE.Diagnostic.Refinement.Concrete.comparison,
  SHIGURE.Diagnostic.Refinement.Concrete.renamed,
  SHIGURE.Diagnostic.Refinement.voc,
  SHIGURE.Diagnostic.Refinement.moveCover,
  SHIGURE.Diagnostic.Refinement.move_closure,
  SHIGURE.Diagnostic.Refinement.move_bits,
  SHIGURE.Diagnostic.Refinement.Retained.Evidence,
  SHIGURE.Diagnostic.Refinement.Retained.translate,
  SHIGURE.Diagnostic.Refinement.Retained.translate_value,
  SHIGURE.Diagnostic.Refinement.Retained.Row,
  SHIGURE.Diagnostic.Refinement.Retained.restrictInput,
  SHIGURE.Diagnostic.Refinement.Retained.select,
  SHIGURE.Diagnostic.Refinement.Retained.restrictRow,
  SHIGURE.Diagnostic.Refinement.Retained.mem_restrict_facts,
  SHIGURE.Diagnostic.Refinement.Retained.retained_origin,
  SHIGURE.Diagnostic.Refinement.Retained.mem_restrict_evidence,
  SHIGURE.Diagnostic.Refinement.Retained.observeWith,
  SHIGURE.Diagnostic.Refinement.Retained.observe,
  SHIGURE.Diagnostic.Refinement.Retained.observe_eq,
  SHIGURE.Diagnostic.Refinement.Retained.restricted_read,
  SHIGURE.Diagnostic.Refinement.Retained.sampleData,
  SHIGURE.Diagnostic.Refinement.Retained.sample_preserved,
  SHIGURE.Diagnostic.Refinement.Retained.refs,
  SHIGURE.Diagnostic.Refinement.Retained.support,
  SHIGURE.Diagnostic.Refinement.Retained.sample_local,
  SHIGURE.Diagnostic.Refinement.Retained.restrictionComparison,
  SHIGURE.Diagnostic.Refinement.Retained.observationComparison,
  SHIGURE.Diagnostic.Refinement.Retained.restricted_comparison,
  SHIGURE.Diagnostic.Refinement.sourceEquiv,
  SHIGURE.Diagnostic.Refinement.sourceEquiv_apply,
  SHIGURE.Diagnostic.Refinement.moveRows,
  SHIGURE.Diagnostic.Refinement.moveRead,
  SHIGURE.Diagnostic.Refinement.moveRead_eq,
  SHIGURE.Diagnostic.Refinement.rowData,
  SHIGURE.Diagnostic.Refinement.moveData_eq,
  SHIGURE.Diagnostic.Refinement.Concrete.row_compare_swap,
  SHIGURE.Diagnostic.Refinement.rowLaw,
  SHIGURE.Diagnostic.Refinement.movedLaw,
  SHIGURE.Diagnostic.Refinement.movedLaw_eq,
  SHIGURE.Diagnostic.Refinement.rowLawData_eq,
  SHIGURE.Diagnostic.Refinement.Slot.refs,
  SHIGURE.Diagnostic.Refinement.Slot.refs_move,
  SHIGURE.Diagnostic.Refinement.Entries,
  SHIGURE.Diagnostic.Refinement.moveSlots,
  SHIGURE.Diagnostic.Refinement.rowEquiv,
  SHIGURE.Diagnostic.Refinement.rowRefs,
  SHIGURE.Diagnostic.Refinement.rowRefs_move,
  SHIGURE.Diagnostic.Refinement.rows_compare,
  SHIGURE.Diagnostic.Refinement.mate_rows_compare,
  SHIGURE.Diagnostic.Refinement.Slot,
  SHIGURE.Diagnostic.Refinement.Slot.Value,
  SHIGURE.Diagnostic.Refinement.Slot.move,
  SHIGURE.Diagnostic.Refinement.Slot.reindex,
  SHIGURE.Diagnostic.Refinement.Slot.reindex_fact,
  SHIGURE.Diagnostic.Refinement.Slot.reindex_args,
  SHIGURE.Diagnostic.Refinement.Slot.reindex_observe,
  SHIGURE.Diagnostic.Refinement.Slot.reindex_law,
  SHIGURE.Diagnostic.Refinement.Slot.reindex_evidence,
  SHIGURE.Diagnostic.Refinement.rowEquiv_symm_cast,
  SHIGURE.Diagnostic.Refinement.rowEquiv_symm_observe,
  SHIGURE.Diagnostic.Refinement.rowEquiv_symm_law,
  SHIGURE.Diagnostic.Refinement.Concrete.pos,
  SHIGURE.Diagnostic.Refinement.Concrete.lawAt,
  SHIGURE.Diagnostic.Refinement.Concrete.slot_pos,
  SHIGURE.Diagnostic.Refinement.Concrete.samples_law,
  SHIGURE.Diagnostic.Refinement.Concrete.samples_compare,
  SHIGURE.Diagnostic.Refinement.Concrete.slots,
  SHIGURE.Diagnostic.Refinement.Concrete.samples,
  SHIGURE.Diagnostic.Refinement.Concrete.samples_test,
  SHIGURE.Diagnostic.Refinement.Concrete.samples_refs,
  SHIGURE.Diagnostic.Refinement.Concrete.samples_move,
  SHIGURE.Diagnostic.Refinement.Tuple,
  SHIGURE.Diagnostic.Refinement.tupleEquiv,
  SHIGURE.Diagnostic.Refinement.tupleEquiv_fact,
  SHIGURE.Diagnostic.Refinement.tupleEquiv_observe,
  SHIGURE.Diagnostic.Refinement.tupleEquiv_law,
  SHIGURE.Diagnostic.Refinement.tupleEquiv_assignment,
  SHIGURE.Diagnostic.Refinement.tupleData_eq,
  SHIGURE.Diagnostic.Refinement.tupleValue_eq,
  SHIGURE.Diagnostic.Refinement.tuple_compare,
  SHIGURE.Diagnostic.Refinement.Concrete.row,
  SHIGURE.Diagnostic.Refinement.Concrete.distinguishes_law,
  SHIGURE.Diagnostic.Refinement.Concrete.row_map,
  SHIGURE.Diagnostic.Refinement.tupleRefs,
  SHIGURE.Diagnostic.Refinement.tupleRefs_map,
  SHIGURE.Diagnostic.Refinement.tupleData,
  SHIGURE.Diagnostic.Refinement.tupleData_map,
  SHIGURE.Diagnostic.Refinement.witnessEquiv,
  SHIGURE.Diagnostic.Refinement.witnessEquiv_value,
  SHIGURE.Diagnostic.Refinement.witnessEquiv_symm_value
]

end SHIGURE.AxiomAudit.Part5RefinementRename

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5RefinementRename
