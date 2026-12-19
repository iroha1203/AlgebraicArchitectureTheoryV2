import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.CompleteAtoms
import Formal.SHIGURE.Part5.Transport.CompleteBits
import Formal.SHIGURE.Part5.Transport.CompleteBitsTest
import Formal.SHIGURE.Part5.Transport.CompleteComposition
import Formal.SHIGURE.Part5.Transport.CompleteCoordinates
import Formal.SHIGURE.Part5.Transport.CompleteEdges
import Formal.SHIGURE.Part5.Transport.CompleteEquivalence
import Formal.SHIGURE.Part5.Transport.CompleteEvaluation
import Formal.SHIGURE.Part5.Transport.CompleteFixed
import Formal.SHIGURE.Part5.Transport.CompleteFixedSolutions
import Formal.SHIGURE.Part5.Transport.CompleteFromRow
import Formal.SHIGURE.Part5.Transport.CompleteInterchange
import Formal.SHIGURE.Part5.Transport.CompleteMeaning
import Formal.SHIGURE.Part5.Transport.CompleteMixed
import Formal.SHIGURE.Part5.Transport.CompleteModeComparison
import Formal.SHIGURE.Part5.Transport.CompleteModeFamily
import Formal.SHIGURE.Part5.Transport.CompleteModes
import Formal.SHIGURE.Part5.Transport.CompleteObservation
import Formal.SHIGURE.Part5.Transport.CompletePrimitive
import Formal.SHIGURE.Part5.Transport.CompletePrimitiveEvaluation
import Formal.SHIGURE.Part5.Transport.CompletePrimitiveLaws
import Formal.SHIGURE.Part5.Transport.CompletePrimitiveTest
import Formal.SHIGURE.Part5.Transport.CompleteRaw
import Formal.SHIGURE.Part5.Transport.CompleteReading
import Formal.SHIGURE.Part5.Transport.CompleteRecords
import Formal.SHIGURE.Part5.Transport.CompleteRelations
import Formal.SHIGURE.Part5.Transport.CompleteRestriction
import Formal.SHIGURE.Part5.Transport.CompleteTest
import Formal.SHIGURE.Part5.Transport.CompleteTestTypes
import Formal.SHIGURE.Part5.Transport.CompleteValues
import Formal.SHIGURE.Part5.Transport.CompleteCommutes
import Formal.SHIGURE.Part5.Transport.CompleteContextIso
import Formal.SHIGURE.Part5.Transport.CompleteEndpointRoute
import Formal.SHIGURE.Part5.Transport.CompleteInverse
import Formal.SHIGURE.Part5.Transport.CompleteInverseRelations
import Formal.SHIGURE.Part5.Transport.CompleteMarkedSquare
import Formal.SHIGURE.Part5.Transport.CompleteMovedRoute
import Formal.SHIGURE.Part5.Transport.CompleteRouteIso
import Formal.SHIGURE.Part5.Transport.CompleteRoutes

/-! # 第14章 §14.5　完全対応と解族の同値の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5CompleteSolutions

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Solution.Complete.sortEquiv,
  SHIGURE.Transport.Solution.Complete.Atom,
  SHIGURE.Transport.Solution.Complete.Atom.source,
  SHIGURE.Transport.Solution.Complete.Atom.components,
  SHIGURE.Transport.Solution.Complete.Atom.map,
  SHIGURE.Transport.Solution.Complete.Bits.flip,
  SHIGURE.Transport.Solution.Complete.Bits.swap,
  SHIGURE.Transport.Solution.Complete.Bits.coord,
  SHIGURE.Transport.Solution.Complete.Bits.positive,
  SHIGURE.Transport.Solution.Complete.Bits.moved,
  SHIGURE.Transport.Solution.Complete.Bits.read,
  SHIGURE.Transport.Solution.Complete.Bits.raw,
  SHIGURE.Transport.Solution.Complete.Bits.choose,
  SHIGURE.Transport.Solution.Complete.Bits.choose_test,
  SHIGURE.Transport.Solution.Complete.Bits.equivalent,
  SHIGURE.Transport.Solution.Complete.Bits.candidate,
  SHIGURE.Transport.Solution.Complete.Bits.empty,
  SHIGURE.Transport.Solution.Complete.Bits.relations,
  SHIGURE.Transport.Solution.Complete.Coordinates.compositionIso,
  SHIGURE.Transport.Solution.Complete.Coordinates.composition_witnesses,
  SHIGURE.Transport.Solution.Complete.Coordinates.middleMap,
  SHIGURE.Transport.Solution.Complete.Coordinates.middle,
  SHIGURE.Transport.Solution.Complete.Coordinates.middle_map,
  SHIGURE.Transport.Solution.Complete.Coordinates,
  SHIGURE.Transport.Solution.Complete.Coordinates.tuple,
  SHIGURE.Transport.Solution.Complete.Coordinates.region,
  SHIGURE.Transport.Solution.Complete.Coordinates.region_iff,
  SHIGURE.Transport.Solution.Complete.Coordinates.allowed,
  SHIGURE.Transport.Solution.Complete.Coordinates.target,
  SHIGURE.Transport.Solution.Complete.Coordinates.forward,
  SHIGURE.Transport.Solution.Complete.Coordinates.backward,
  SHIGURE.Transport.Solution.Complete.Coordinates.back_candidate,
  SHIGURE.Transport.Solution.Complete.Coordinates.forth_candidate,
  SHIGURE.Transport.Solution.Complete.Coordinates.restored,
  SHIGURE.Transport.Solution.Complete.Coordinates.graph,
  SHIGURE.Transport.Solution.Complete.Coordinates.generator,
  SHIGURE.Transport.Solution.Complete.Coordinates.edges,
  SHIGURE.Transport.Solution.Complete.Coordinates.sound,
  SHIGURE.Transport.Solution.Complete.Coordinates.markedEquivalence,
  SHIGURE.Transport.Solution.Complete.Coordinates.formula,
  SHIGURE.Transport.Solution.Complete.Coordinates.solutions,
  SHIGURE.Transport.Solution.Complete.Coordinates.equivalent,
  SHIGURE.Transport.Solution.Complete.Evaluation.Layout,
  SHIGURE.Transport.Solution.Complete.Evaluation.standard,
  SHIGURE.Transport.Solution.Complete.Evaluation.leaf,
  SHIGURE.Transport.Solution.Complete.Evaluation.read,
  SHIGURE.Transport.Solution.Complete.Evaluation.move,
  SHIGURE.Transport.Solution.Complete.Evaluation.respects,
  SHIGURE.Transport.Solution.Complete.Coordinates.diagram,
  SHIGURE.Transport.Solution.Complete.Coordinates.identification,
  SHIGURE.Transport.Solution.Complete.Coordinates.identification_hom_app,
  SHIGURE.Transport.Solution.Complete.Coordinates.diagramIso,
  SHIGURE.Transport.Solution.Complete.Coordinates.fixed,
  SHIGURE.Transport.Solution.Complete.Coordinates.solutions_fixed,
  SHIGURE.Transport.Solution.Complete.Coordinates.solutions_fixed_map,
  SHIGURE.Transport.Solution.Complete.Coordinates.solutions_fixed_restrict,
  SHIGURE.Transport.Solution.Complete.Coordinates.solutions_fixed_map_restrict,
  SHIGURE.Transport.Solution.Complete.from_row,
  SHIGURE.Transport.Solution.Complete.Coordinates.swap,
  SHIGURE.Transport.Solution.Complete.Coordinates.square_swap,
  SHIGURE.Transport.Solution.Complete.Coordinates.coefficient,
  SHIGURE.Transport.Solution.Complete.Coordinates.undo,
  SHIGURE.Transport.Solution.Complete.Coordinates.undoIso,
  SHIGURE.Transport.Solution.Complete.Coordinates.meaning,
  SHIGURE.Transport.Solution.Complete.Coordinates.square,
  SHIGURE.Transport.Solution.Complete.Coordinates.marked,
  SHIGURE.Transport.Solution.Complete.Coordinates.marked_equivalence,
  SHIGURE.Transport.Solution.Complete.Coordinates.mixed,
  SHIGURE.Transport.Solution.Complete.Coordinates.mixed_middle,
  SHIGURE.Transport.Solution.Complete.Coordinates.solutions_compare,
  SHIGURE.Transport.Solution.Complete.Coordinates.formula_compare,
  SHIGURE.Transport.Solution.Complete.Coordinates.family_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.fixed_chosen_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.copying_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.fixed_copying_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.polynomial_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.fixed_polynomial_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.tensor_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.fixed_tensor_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.domain_equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.fixed_domain_equivalent,
  SHIGURE.Transport.Solution.Complete.Atom.state_apply,
  SHIGURE.Transport.Solution.Complete.Atom.observe,
  SHIGURE.Transport.Solution.Complete.RecordType,
  SHIGURE.Transport.Solution.Complete.RecordType.reindex,
  SHIGURE.Transport.Solution.Complete.RecordType.target,
  SHIGURE.Transport.Solution.Complete.RecordType.change,
  SHIGURE.Transport.Solution.Complete.RecordType.partialMap,
  SHIGURE.Transport.Solution.Complete.RecordType.coordinates,
  SHIGURE.Transport.Solution.Complete.Evaluation.TypedLayout,
  SHIGURE.Transport.Solution.Complete.Evaluation.layout,
  SHIGURE.Transport.Solution.Complete.Evaluation.move_typed_node,
  SHIGURE.Transport.Solution.Complete.RecordType.change_atom,
  SHIGURE.Transport.Solution.Complete.RecordType.change_fixed,
  SHIGURE.Transport.Solution.Complete.RecordType.change_discrete,
  SHIGURE.Transport.Solution.Complete.RecordType.change_pair,
  SHIGURE.Transport.Solution.Complete.RecordType.change_arrow,
  SHIGURE.Transport.Solution.Complete.RecordType.change_apply,
  SHIGURE.Transport.Solution.Complete.RecordType.change_comp,
  SHIGURE.Transport.Solution.Complete.RecordType.change_region,
  SHIGURE.Transport.Solution.Complete.RecordType.mem_region_iff,
  SHIGURE.Transport.Solution.Complete.RecordType.change_domain,
  SHIGURE.Transport.Solution.Complete.RecordType.change_partial,
  SHIGURE.Transport.Solution.Complete.RecordType.change_pi,
  SHIGURE.Transport.Solution.Complete.RecordType.change_sigma,
  SHIGURE.Transport.Solution.Complete.RecordType.move_equal,
  SHIGURE.Transport.Solution.Complete.RecordType.move_member,
  SHIGURE.Transport.Solution.Complete.StateTest.coord,
  SHIGURE.Transport.Solution.Complete.StateTest.state,
  SHIGURE.Transport.Solution.Complete.StateTest.value,
  SHIGURE.Transport.Solution.Complete.StateTest.Raw,
  SHIGURE.Transport.Solution.Complete.StateTest.record,
  SHIGURE.Transport.Solution.Complete.StateTest.data,
  SHIGURE.Transport.Solution.Complete.StateTest.change,
  SHIGURE.Transport.Solution.Complete.StateTest.input,
  SHIGURE.Transport.Solution.Complete.StateTest.interpret,
  SHIGURE.Transport.Solution.Complete.StateTest.observation,
  SHIGURE.Transport.Solution.Complete.StateTest.start,
  SHIGURE.Transport.Solution.Complete.StateTest.accepts,
  SHIGURE.Transport.Solution.Complete.StateTest.rawGroupoid,
  SHIGURE.Transport.Solution.Complete.StateTest.rules,
  SHIGURE.Transport.Solution.Complete.StateTest.equivalent,
  SHIGURE.Transport.Solution.Complete.Coordinates.verticalRaw,
  SHIGURE.Transport.Solution.Complete.Coordinates.raw_back,
  SHIGURE.Transport.Solution.Complete.Coordinates.raw_forth,
  SHIGURE.Transport.Solution.Complete.Coordinates.raw_square,
  SHIGURE.Transport.Solution.Complete.Coordinates.raw_id,
  SHIGURE.Transport.Solution.Complete.Coordinates.raw_comp,
  SHIGURE.Transport.Solution.Complete.Coordinates.acceptable,
  SHIGURE.Transport.Solution.Complete.Coordinates.accepts,
  SHIGURE.Transport.Solution.Complete.Coordinates.restore_accepts,
  SHIGURE.Transport.Solution.Complete.Coordinates.rules,
  SHIGURE.Transport.Solution.Complete.Coordinates.reading,
  SHIGURE.Transport.Solution.Complete.Coordinates.admitted_equivalence,
  SHIGURE.Transport.Solution.Complete.Coordinates.group,
  SHIGURE.Transport.Solution.Complete.Coordinates.restore,
  SHIGURE.Transport.Solution.Complete.Coordinates.restore_equivalence,
  SHIGURE.Transport.Solution.Complete.Coordinates.back,
  SHIGURE.Transport.Solution.Complete.Coordinates.restore_injective,
  SHIGURE.Transport.Solution.Complete.Coordinates.arrows,
  SHIGURE.Transport.Solution.Complete.Coordinates.returnIso,
  SHIGURE.Transport.Solution.Complete.Coordinates.raw_equivalence,
  SHIGURE.Transport.Solution.Complete.Coordinates.ImageRelation,
  SHIGURE.Transport.Solution.Complete.Coordinates.syntaxData,
  SHIGURE.Transport.Solution.Complete.Coordinates.relations,
  SHIGURE.Transport.Solution.Complete.Coordinates.relations_sound,
  SHIGURE.Transport.Solution.Complete.Coordinates.vertical,
  SHIGURE.Transport.Solution.Complete.Coordinates.commutes,
  SHIGURE.Transport.Solution.Complete.Coordinates.candidate,
  SHIGURE.Transport.Solution.Complete.Coordinates.paste,
  SHIGURE.Transport.Solution.Complete.Coordinates.select,
  SHIGURE.Transport.Solution.Complete.Coordinates.vertical_id,
  SHIGURE.Transport.Solution.Complete.Coordinates.vertical_comp,
  SHIGURE.Transport.Solution.Complete.Coordinates.preserves,
  SHIGURE.Transport.Solution.Complete.Coordinates.witnesses,
  SHIGURE.Transport.Solution.Complete.Test,
  SHIGURE.Transport.Solution.Complete.Test.holds,
  SHIGURE.Transport.Solution.Complete.Test.move,
  SHIGURE.Transport.Solution.Complete.Test.move_iff,
  SHIGURE.Transport.Solution.Complete.Test.relation,
  SHIGURE.Transport.Solution.Complete.Test.holds_relation,
  SHIGURE.Transport.Solution.Complete.Condition,
  SHIGURE.Transport.Solution.Complete.Condition.test,
  SHIGURE.Transport.Solution.Complete.Condition.represents,
  SHIGURE.Transport.Solution.Complete.Evaluation.values,
  SHIGURE.Transport.Solution.Complete.Evaluation.natural,
  SHIGURE.Transport.Solution.Complete.Evaluation.maps,
  SHIGURE.Transport.Solution.Complete.Evaluation.reverseSquare,
  SHIGURE.Transport.Solution.Complete.Evaluation.vertical,
  SHIGURE.Transport.Solution.Complete.Reindex.commutes,
  SHIGURE.Transport.Solution.Complete.Coordinates.down_raw,
  SHIGURE.Transport.Solution.Complete.Coordinates.down_data,
  SHIGURE.Transport.Solution.Complete.Coordinates.original,
  SHIGURE.Transport.Solution.Complete.Coordinates.contextIso,
  SHIGURE.Transport.Solution.Complete.Coordinates.lift_equivalence,
  SHIGURE.Transport.Solution.Complete.Coordinates.horizontalSolutions,
  SHIGURE.Transport.Solution.Complete.Coordinates.source_route,
  SHIGURE.Transport.Solution.Complete.Coordinates.target_route,
  SHIGURE.Transport.Solution.Complete.Coordinates.inverseEdges,
  SHIGURE.Transport.Solution.Complete.Coordinates.free_back,
  SHIGURE.Transport.Solution.Complete.Coordinates.free_forth,
  SHIGURE.Transport.Solution.Complete.Coordinates.inverse_sound,
  SHIGURE.Transport.Solution.Complete.Coordinates.image_relation_inverse_iff,
  SHIGURE.Transport.Solution.Complete.Coordinates.image_relation_iff,
  SHIGURE.Transport.Solution.Complete.Coordinates.inverse_relations,
  SHIGURE.Transport.Solution.Complete.Coordinates.syntax_back,
  SHIGURE.Transport.Solution.Complete.Coordinates.syntax_forth,
  SHIGURE.Transport.Solution.Complete.Reindex.marks,
  SHIGURE.Transport.Solution.Complete.Reindex.markedSquare,
  SHIGURE.Transport.Solution.Complete.Reindex.lift,
  SHIGURE.Transport.Solution.Complete.Reindex.moved,
  SHIGURE.Transport.Solution.Complete.Reindex.change,
  SHIGURE.Transport.Solution.Complete.Reindex.change_valid,
  SHIGURE.Transport.Solution.Complete.Reindex.horizontal,
  SHIGURE.Transport.Solution.Complete.Reindex.valid,
  SHIGURE.Transport.Solution.Complete.Reindex.solutionIso,
  SHIGURE.Transport.Solution.Complete.Reindex.stage,
  SHIGURE.Transport.Solution.Complete.Reindex.across,
  SHIGURE.Transport.Solution.Complete.Reindex.down,
  SHIGURE.Transport.Solution.Complete.Reindex.compare
]

end SHIGURE.AxiomAudit.Part5CompleteSolutions

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5CompleteSolutions
