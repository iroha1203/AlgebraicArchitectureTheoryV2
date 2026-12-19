import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.LedgerComparison
import Formal.SHIGURE.Part5.Transport.LedgerExample
import Formal.SHIGURE.Part5.Transport.LedgerOperations
import Formal.SHIGURE.Part5.Transport.LedgerSquare
import Formal.SHIGURE.Part5.Transport.LedgerWords
import Formal.SHIGURE.Part5.Transport.ProtocolRestriction
import Formal.SHIGURE.Part5.Transport.ProtocolSwap
import Formal.SHIGURE.Part5.Transport.RenameBase
import Formal.SHIGURE.Part5.Transport.RenameComposition
import Formal.SHIGURE.Part5.Transport.RenameExample
import Formal.SHIGURE.Part5.Transport.RenameFacts
import Formal.SHIGURE.Part5.Transport.ViewFunctor
import Formal.SHIGURE.Part5.Transport.ViewProduct
import Formal.SHIGURE.Part5.Transport.ViewRestriction

/-! # 第14章 §14.4　名前・制限と台帳の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ReadingExamples

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Account.projection_apply,
  SHIGURE.Transport.Account.change_state,
  SHIGURE.Transport.Account.projection_read,
  SHIGURE.Transport.Account.projection_apply_op,
  SHIGURE.Transport.Account.square_left,
  SHIGURE.Transport.Account.square_right,
  SHIGURE.Transport.Account.change_square,
  SHIGURE.Transport.Account.square_comp,
  SHIGURE.Transport.Account.square_id,
  SHIGURE.Transport.Account.Test.unchanged,
  SHIGURE.Transport.Account.Test.fails,
  SHIGURE.Transport.Account.Test.translation_matters,
  SHIGURE.Transport.Account.Test.rational,
  SHIGURE.Transport.Account.deposit,
  SHIGURE.Transport.Account.transfer,
  SHIGURE.Transport.Account.collect,
  SHIGURE.Transport.Account.apply_eq,
  SHIGURE.Transport.Account.compact_eq,
  SHIGURE.Transport.Account.read_deposit,
  SHIGURE.Transport.Account.read_transfer,
  SHIGURE.Transport.Account.read_collect,
  SHIGURE.Transport.Account.idempotent,
  SHIGURE.Transport.Account.collect_deposit,
  SHIGURE.Transport.Account.collect_transfer,
  SHIGURE.Transport.Account.splitObject,
  SHIGURE.Transport.Account.singleObject,
  SHIGURE.Transport.Account.projection,
  SHIGURE.Transport.Account.change,
  SHIGURE.Transport.Account.change_apply,
  SHIGURE.Transport.Account.change_twice,
  SHIGURE.Transport.Account.change_project,
  SHIGURE.Transport.Account.compare,
  SHIGURE.Transport.Account.read_compare,
  SHIGURE.Transport.Account.square,
  SHIGURE.Transport.Account.compare_collect,
  SHIGURE.Transport.Account.compare_deposit,
  SHIGURE.Transport.Account.compare_transfer,
  SHIGURE.Transport.Account.collectTranslation,
  SHIGURE.Transport.Account.collectTranslation_apply,
  SHIGURE.Transport.Account.collectTranslation_compact,
  SHIGURE.Transport.Account.translation_collect_word,
  SHIGURE.Transport.Account.collectMap,
  SHIGURE.Transport.Account.collectMap_apply,
  SHIGURE.Transport.Account.collect_forward,
  SHIGURE.Transport.Account.split_run_dom,
  SHIGURE.Transport.Account.collect_word,
  SHIGURE.Transport.Account.projection_collect,
  SHIGURE.Transport.Account.projection_collect_word,
  SHIGURE.Transport.Execution.restriction,
  SHIGURE.Transport.Execution.state,
  SHIGURE.Transport.Execution.run,
  SHIGURE.Transport.Execution.observe,
  SHIGURE.Transport.Execution.map,
  SHIGURE.Transport.Execution.paths,
  SHIGURE.Transport.Execution.paths_edge,
  SHIGURE.Transport.Execution.restriction_edge,
  SHIGURE.Transport.Execution.Swap.noEdges,
  SHIGURE.Transport.Execution.Swap.inclusion,
  SHIGURE.Transport.Execution.Swap.vertex,
  SHIGURE.Transport.Execution.Swap.loop,
  SHIGURE.Transport.Execution.Swap.observation,
  SHIGURE.Transport.Execution.Swap.states,
  SHIGURE.Transport.Execution.Swap.protocol,
  SHIGURE.Transport.Execution.Swap.loop_apply,
  SHIGURE.Transport.Execution.Swap.forgetEdge,
  SHIGURE.Transport.Execution.Swap.forgetEdge_map_id,
  SHIGURE.Transport.Execution.Swap.constant,
  SHIGURE.Transport.Execution.Swap.constant_apply,
  SHIGURE.Transport.Execution.Swap.constant_not_commute,
  SHIGURE.Transport.Execution.Swap.constant_not_mem_range,
  SHIGURE.Transport.Execution.Swap.forgetEdge_not_full,
  SHIGURE.Transport.Exact.Rename.renamed,
  SHIGURE.Transport.Exact.Rename.forward,
  SHIGURE.Transport.Exact.Rename.backward,
  SHIGURE.Transport.Exact.Rename.iso,
  SHIGURE.Transport.Exact.Rename.iso_index,
  SHIGURE.Transport.Exact.Rename.strong,
  SHIGURE.Transport.Exact.Rename.names_comp,
  SHIGURE.Transport.Exact.Rename.inputs_comp,
  SHIGURE.Transport.Exact.Rename.comparison,
  SHIGURE.Transport.Exact.Rename.Pair.source,
  SHIGURE.Transport.Exact.Rename.Pair.realization,
  SHIGURE.Transport.Exact.Rename.Pair.sameValues,
  SHIGURE.Transport.Exact.Rename.Pair.sameValues_lang,
  SHIGURE.Transport.Exact.Rename.Pair.entry,
  SHIGURE.Transport.Exact.Rename.Pair.distinguish,
  SHIGURE.Transport.Exact.Rename.Pair.record,
  SHIGURE.Transport.Exact.Rename.Pair.swap,
  SHIGURE.Transport.Exact.Rename.Pair.swaps,
  SHIGURE.Transport.Exact.Rename.declarations,
  SHIGURE.Transport.Exact.Rename.declarations_comp,
  SHIGURE.Transport.Exact.Rename.facts,
  SHIGURE.Transport.Exact.Rename.facts_apply,
  SHIGURE.Transport.Exact.Rename.selected,
  SHIGURE.Transport.Exact.Rename.label,
  SHIGURE.Transport.Exact.Rename.graph,
  SHIGURE.Transport.Exact.Rename.facts_comp,
  SHIGURE.Transport.Exact.Rename.apply_name,
  SHIGURE.Transport.View.read_map,
  SHIGURE.Transport.View.write_map,
  SHIGURE.Transport.View.state,
  SHIGURE.Transport.View.get_state,
  SHIGURE.Transport.View.state_put,
  SHIGURE.Transport.View.arrow,
  SHIGURE.Transport.View.restriction,
  SHIGURE.Transport.View.restriction_state,
  SHIGURE.Transport.View.product,
  SHIGURE.Transport.View.productEquiv,
  SHIGURE.Transport.View.product_get,
  SHIGURE.Transport.View.product_put,
  SHIGURE.Transport.View.inclusion,
  SHIGURE.Transport.View.inclusion_symm,
  SHIGURE.Transport.View.zero,
  SHIGURE.Transport.View.retained,
  SHIGURE.Transport.View.removed,
  SHIGURE.Transport.View.two_views,
  SHIGURE.Transport.View.read,
  SHIGURE.Transport.View.write,
  SHIGURE.Transport.View.write_read,
  SHIGURE.Transport.View.read_write,
  SHIGURE.Transport.View.write_write,
  SHIGURE.Transport.View.States,
  SHIGURE.Transport.View.get,
  SHIGURE.Transport.View.get_spec,
  SHIGURE.Transport.View.put,
  SHIGURE.Transport.View.put_get,
  SHIGURE.Transport.View.get_put,
  SHIGURE.Transport.View.put_put,
  SHIGURE.Transport.View.restrict
]

end SHIGURE.AxiomAudit.Part5ReadingExamples

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ReadingExamples
