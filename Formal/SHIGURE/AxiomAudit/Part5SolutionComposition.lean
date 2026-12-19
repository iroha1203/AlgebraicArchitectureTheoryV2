import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.CompositionAction
import Formal.SHIGURE.Part5.Transport.CompositionComparison
import Formal.SHIGURE.Part5.Transport.CompositionExecution
import Formal.SHIGURE.Part5.Transport.CompositionInsert
import Formal.SHIGURE.Part5.Transport.CompositionLedger
import Formal.SHIGURE.Part5.Transport.CompositionLedgerTest
import Formal.SHIGURE.Part5.Transport.CompositionPairs
import Formal.SHIGURE.Part5.Transport.CompositionSolution
import Formal.SHIGURE.Part5.Transport.CompositionStandard
import Formal.SHIGURE.Part5.Transport.CompositionTest
import Formal.SHIGURE.Part5.Transport.CompositionTotal
import Formal.SHIGURE.Part5.Transport.CompositionTransport
import Formal.SHIGURE.Part5.Transport.CompositionWitness
import Formal.SHIGURE.Part5.Transport.CompositionWordTest
import Formal.SHIGURE.Part5.Transport.CompositionWords
import Formal.SHIGURE.Part5.Transport.CompositionAdmitted
import Formal.SHIGURE.Part5.Transport.CompositionDistinct
import Formal.SHIGURE.Part5.Transport.CompositionSeparate

/-! # 第14章 §14.5　記録の合成と輸送の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5SolutionComposition

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Composition.Machine.sim,
  SHIGURE.Transport.Composition.Machine.path_word,
  SHIGURE.Transport.Composition.Machine.path_state,
  SHIGURE.Transport.Composition.Machine.routes,
  SHIGURE.Transport.Composition.Machine.projected,
  SHIGURE.Transport.Composition.joinIso,
  SHIGURE.Transport.Composition.joinedMap,
  SHIGURE.Transport.Composition.comparison,
  SHIGURE.Transport.Composition.Machine,
  SHIGURE.Transport.Composition.Machine.Simulation,
  SHIGURE.Transport.Composition.Machine.Simulation.ext,
  SHIGURE.Transport.Composition.Machine.stay,
  SHIGURE.Transport.Composition.Machine.follow,
  SHIGURE.Transport.Composition.Machine.unchanged,
  SHIGURE.Transport.Composition.Machine.category,
  SHIGURE.Transport.Composition.insert,
  SHIGURE.Transport.Composition.insert_glue,
  SHIGURE.Transport.Composition.via,
  SHIGURE.Transport.Composition.LedgerTest.ledger,
  SHIGURE.Transport.Composition.LedgerTest.compact,
  SHIGURE.Transport.Composition.LedgerTest.display,
  SHIGURE.Transport.Composition.LedgerTest.square,
  SHIGURE.Transport.Composition.LedgerTest.value,
  SHIGURE.Transport.Composition.LedgerTest.flips,
  SHIGURE.Transport.Composition.LedgerTest.stage,
  SHIGURE.Transport.Composition.LedgerTest.pair,
  SHIGURE.Transport.Composition.LedgerTest.endpointIso,
  SHIGURE.Transport.Composition.LedgerTest.joined,
  SHIGURE.Transport.Composition.LedgerTest.result,
  SHIGURE.Transport.Composition.LedgerTest.comparison_records,
  SHIGURE.Transport.Composition.LedgerTest.retained,
  SHIGURE.Transport.Composition.LedgerTest.reversed,
  SHIGURE.Transport.Composition.LedgerTest.compact_word,
  SHIGURE.Transport.Composition.LedgerTest.state,
  SHIGURE.Transport.Composition.LedgerTest.no_unchanged,
  SHIGURE.Transport.Composition.Pair,
  SHIGURE.Transport.Composition.composite,
  SHIGURE.Transport.Composition.composite_square,
  SHIGURE.Transport.Composition.join,
  SHIGURE.Transport.Composition.Joined,
  SHIGURE.Transport.Composition.multiply,
  SHIGURE.Transport.Composition.multiply_hom,
  SHIGURE.Transport.Composition.multiply_map,
  SHIGURE.Transport.Composition.stageArrow,
  SHIGURE.Transport.Composition.stageIso,
  SHIGURE.Transport.Composition.steps,
  SHIGURE.Transport.Composition.paths,
  SHIGURE.Transport.Composition.compatible,
  SHIGURE.Transport.Composition.compatible_pair,
  SHIGURE.Transport.Composition.steps_map,
  SHIGURE.Transport.Composition.interchange,
  SHIGURE.Transport.Composition.direct,
  SHIGURE.Transport.Composition.Switch.arrows,
  SHIGURE.Transport.Composition.Switch.flip,
  SHIGURE.Transport.Composition.Switch.pair,
  SHIGURE.Transport.Composition.Switch.same,
  SHIGURE.Transport.Composition.Switch.kept,
  SHIGURE.Transport.Composition.Switch.dropping_glue,
  SHIGURE.Transport.Composition.map_composite,
  SHIGURE.Transport.Composition.composite_base,
  SHIGURE.Transport.Composition.composite_state,
  SHIGURE.Transport.Composition.map_composite_base,
  SHIGURE.Transport.Composition.map_composite_state,
  SHIGURE.Transport.Composition.strictPair,
  SHIGURE.Transport.Composition.composite_strictPair,
  SHIGURE.Transport.Composition.strictPair_base,
  SHIGURE.Transport.Composition.strictPair_state,
  SHIGURE.Transport.Composition.map_composite_strictPair,
  SHIGURE.Transport.Composition.map_strictPair_base,
  SHIGURE.Transport.Composition.map_strictPair_state,
  SHIGURE.Transport.Composition.both,
  SHIGURE.Transport.Composition.both_glue,
  SHIGURE.Transport.Composition.both_fst,
  SHIGURE.Transport.Composition.both_snd,
  SHIGURE.Transport.Composition.cancel_source,
  SHIGURE.Transport.Composition.outer,
  SHIGURE.Transport.Composition.ordered,
  SHIGURE.Transport.Composition.ordered_steps,
  SHIGURE.Transport.Composition.ordered_paths,
  SHIGURE.Transport.Composition.ordered_agree,
  SHIGURE.Transport.Composition.stage_values,
  SHIGURE.Transport.Composition.LedgerTest.stay,
  SHIGURE.Transport.Composition.LedgerTest.second_edge,
  SHIGURE.Transport.Composition.LedgerTest.words,
  SHIGURE.Transport.Composition.LedgerTest.states,
  SHIGURE.Transport.Composition.LedgerTest.keeping_compact,
  SHIGURE.Transport.Composition.translation_ext,
  SHIGURE.Transport.Composition.translation_assoc,
  SHIGURE.Transport.Composition.word_of_translation_eq,
  SHIGURE.Transport.Composition.word_square,
  SHIGURE.Transport.Composition.translation_pasting,
  SHIGURE.Transport.Composition.word_pasting,
  SHIGURE.Transport.Composition.state_pasting,
  SHIGURE.Transport.Composition.admittedIso,
  SHIGURE.Transport.Composition.witnesses,
  SHIGURE.Transport.Composition.witnesses_after,
  SHIGURE.Transport.Composition.witnesses_before,
  SHIGURE.Transport.Composition.witnesses_agree,
  SHIGURE.Transport.Composition.witnesses_map,
  SHIGURE.Transport.Composition.Distinct.edges,
  SHIGURE.Transport.Composition.Distinct.display,
  SHIGURE.Transport.Composition.Distinct.square,
  SHIGURE.Transport.Composition.Distinct.pair,
  SHIGURE.Transport.Composition.Distinct.no_shared,
  SHIGURE.Transport.Composition.Distinct.keeps,
  SHIGURE.Transport.Composition.separate,
  SHIGURE.Transport.Composition.separate_map,
  SHIGURE.Transport.Composition.separate_witnesses
]

end SHIGURE.AxiomAudit.Part5SolutionComposition

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5SolutionComposition
