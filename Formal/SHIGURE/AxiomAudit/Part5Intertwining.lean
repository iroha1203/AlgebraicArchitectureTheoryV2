import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.IntertwiningAction
import Formal.SHIGURE.Part5.Transport.IntertwiningChart
import Formal.SHIGURE.Part5.Transport.IntertwiningClosure
import Formal.SHIGURE.Part5.Transport.IntertwiningCollapse
import Formal.SHIGURE.Part5.Transport.IntertwiningComparisonTest
import Formal.SHIGURE.Part5.Transport.IntertwiningComposition
import Formal.SHIGURE.Part5.Transport.IntertwiningCompositionSingle
import Formal.SHIGURE.Part5.Transport.IntertwiningFailure
import Formal.SHIGURE.Part5.Transport.IntertwiningGraph
import Formal.SHIGURE.Part5.Transport.IntertwiningGroupoid
import Formal.SHIGURE.Part5.Transport.IntertwiningHidden
import Formal.SHIGURE.Part5.Transport.IntertwiningIdentity
import Formal.SHIGURE.Part5.Transport.IntertwiningIso
import Formal.SHIGURE.Part5.Transport.IntertwiningMap
import Formal.SHIGURE.Part5.Transport.IntertwiningMarks
import Formal.SHIGURE.Part5.Transport.IntertwiningMaximal
import Formal.SHIGURE.Part5.Transport.IntertwiningNormal
import Formal.SHIGURE.Part5.Transport.IntertwiningPins
import Formal.SHIGURE.Part5.Transport.IntertwiningQualified
import Formal.SHIGURE.Part5.Transport.IntertwiningReading
import Formal.SHIGURE.Part5.Transport.IntertwiningRecovery
import Formal.SHIGURE.Part5.Transport.IntertwiningRestriction
import Formal.SHIGURE.Part5.Transport.IntertwiningSign
import Formal.SHIGURE.Part5.Transport.IntertwiningSquare
import Formal.SHIGURE.Part5.Transport.IntertwiningUnitRestriction
import Formal.SHIGURE.Part5.Transport.IntertwiningVertex
import Formal.SHIGURE.Part5.Transport.IntertwiningWitness

/-! # 第14章 §14.5　生記録の構造比較と係数変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Intertwining

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Constraint.Intertwining.theory,
  SHIGURE.Transport.Constraint.Intertwining.rank,
  SHIGURE.Transport.Constraint.Intertwining.Point,
  SHIGURE.Transport.Constraint.Intertwining.Terms,
  SHIGURE.Transport.Constraint.Intertwining.act,
  SHIGURE.Transport.Constraint.Intertwining.act_id,
  SHIGURE.Transport.Constraint.Intertwining.act_trans,
  SHIGURE.Transport.Constraint.Intertwining.act_map,
  SHIGURE.Transport.Constraint.Intertwining.underlying,
  SHIGURE.Transport.Constraint.Intertwining.node,
  SHIGURE.Transport.Constraint.Intertwining.path,
  SHIGURE.Transport.Constraint.Intertwining.chart,
  SHIGURE.Transport.Constraint.Intertwining.readHom,
  SHIGURE.Transport.Constraint.Intertwining.readHom_comp,
  SHIGURE.Transport.Constraint.Intertwining.readHom_id,
  SHIGURE.Transport.Constraint.Intertwining.readHom_ext,
  SHIGURE.Transport.Constraint.Intertwining.step_eq,
  SHIGURE.Transport.Constraint.Intertwining.symm_symm,
  SHIGURE.Transport.Constraint.Intertwining.matches_symm,
  SHIGURE.Transport.Constraint.Intertwining.symm_transpose,
  SHIGURE.Transport.Constraint.Intertwining.Coherent,
  SHIGURE.Transport.Constraint.Intertwining.coherent_single,
  SHIGURE.Transport.Constraint.Intertwining.pins_id,
  SHIGURE.Transport.Constraint.Intertwining.identity,
  SHIGURE.Transport.Constraint.Intertwining.product,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.rankOne,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.constants,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.constants_bounds,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.record,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.record_vertex,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.swapTerms,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.coherent_identity,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.not_coherent_swap,
  SHIGURE.Transport.Constraint.Intertwining.Example.flip_not_forward,
  SHIGURE.Transport.Constraint.Intertwining.Example.doubled_forward,
  SHIGURE.Transport.Constraint.Intertwining.Example.doubled_functor,
  SHIGURE.Transport.Constraint.Intertwining.Example.doubled_identity_mod_two,
  SHIGURE.Transport.Constraint.Intertwining.Example.restricted_reduction,
  SHIGURE.Transport.Constraint.Intertwining.pins_trans,
  SHIGURE.Transport.Constraint.Intertwining.forward_trans,
  SHIGURE.Transport.Constraint.Intertwining.preserves_comp,
  SHIGURE.Transport.Constraint.Intertwining.primitive_trans,
  SHIGURE.Transport.Constraint.Intertwining.Example.reverseParameter,
  SHIGURE.Transport.Constraint.Intertwining.Example.wrongPin,
  SHIGURE.Transport.Constraint.Intertwining.Example.pins_fail,
  SHIGURE.Transport.Constraint.Intertwining.Example.pins_pass,
  SHIGURE.Transport.Constraint.Intertwining.Example.graph_fails,
  SHIGURE.Transport.Constraint.Intertwining.Example.graph_passes,
  SHIGURE.Transport.Constraint.Intertwining.Example.wrongInverse,
  SHIGURE.Transport.Constraint.Intertwining.Example.same_structure,
  SHIGURE.Transport.Constraint.Intertwining.Example.wrong_inverse_fails,
  SHIGURE.Transport.Constraint.Intertwining.Example.doubled_corresponds,
  SHIGURE.Transport.Constraint.Intertwining.structureAt,
  SHIGURE.Transport.Constraint.Intertwining.Graph,
  SHIGURE.Transport.Constraint.Intertwining.vertex,
  SHIGURE.Transport.Constraint.Intertwining.Primitive,
  SHIGURE.Transport.Constraint.Intertwining.structureAt_map,
  SHIGURE.Transport.Constraint.Intertwining.primitive_map,
  SHIGURE.Transport.Constraint.Intertwining.coherent_iff,
  SHIGURE.Transport.Constraint.Intertwining.allGroupoid,
  SHIGURE.Transport.Constraint.Intertwining.allFunctor,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.withUnit,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.entry,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.collapse,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.same_decision,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.same_graph,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.units_one,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.not_units_zero,
  SHIGURE.Transport.Constraint.Intertwining.Collapse.no_correspondence,
  SHIGURE.Transport.Constraint.Intertwining.sameTerms,
  SHIGURE.Transport.Constraint.Intertwining.freeTheory,
  SHIGURE.Transport.Constraint.Intertwining.preserves_id,
  SHIGURE.Transport.Constraint.Intertwining.forward_id,
  SHIGURE.Transport.Constraint.Intertwining.symm_id,
  SHIGURE.Transport.Constraint.Intertwining.matches_id,
  SHIGURE.Transport.Constraint.Intertwining.vertex_iso,
  SHIGURE.Transport.Constraint.Intertwining.label_symm_map,
  SHIGURE.Transport.Constraint.Intertwining.pins_map,
  SHIGURE.Transport.Constraint.Intertwining.edgeAt_map,
  SHIGURE.Transport.Constraint.Intertwining.valueAt_map,
  SHIGURE.Transport.Constraint.Intertwining.forward_map,
  SHIGURE.Transport.Constraint.Intertwining.matches_map,
  SHIGURE.Transport.Constraint.Intertwining.originalPointEquiv_valueAt,
  SHIGURE.Transport.Constraint.Intertwining.pins_iff,
  SHIGURE.Transport.Constraint.Intertwining.parameter_iff,
  SHIGURE.Transport.Constraint.Intertwining.maximal,
  SHIGURE.Transport.Constraint.Intertwining.allFunctor_rawFunctor,
  SHIGURE.Transport.Constraint.Intertwining.act_normal,
  SHIGURE.Transport.Constraint.Intertwining.forward_normal,
  SHIGURE.Transport.Constraint.Intertwining.matches_normal,
  SHIGURE.Transport.Constraint.Intertwining.edgeAt,
  SHIGURE.Transport.Constraint.Intertwining.valueAt,
  SHIGURE.Transport.Constraint.Intertwining.step,
  SHIGURE.Transport.Constraint.Intertwining.value,
  SHIGURE.Transport.Constraint.Intertwining.Pins,
  SHIGURE.Transport.Constraint.Intertwining.Forward,
  SHIGURE.Transport.Constraint.Intertwining.Matches,
  SHIGURE.Transport.Constraint.Intertwining.rawGroupoid,
  SHIGURE.Transport.Constraint.Intertwining.rawFunctor,
  SHIGURE.Transport.Constraint.Intertwining.rawRules,
  SHIGURE.Transport.Constraint.Intertwining.rawReading,
  SHIGURE.Transport.Constraint.Intertwining.act_ext,
  SHIGURE.Transport.Constraint.Intertwining.recover,
  SHIGURE.Transport.Constraint.Intertwining.matches_iff,
  SHIGURE.Transport.Constraint.Intertwining.rawReading_raw,
  SHIGURE.Transport.Constraint.Intertwining.admitted_normal,
  SHIGURE.Transport.Constraint.Intertwining.admitted_normal_map,
  SHIGURE.Transport.Constraint.Intertwining.admitted_unique,
  SHIGURE.Transport.Constraint.Intertwining.expand,
  SHIGURE.Transport.Constraint.Intertwining.expand_change,
  SHIGURE.Transport.Constraint.Intertwining.Example.signs,
  SHIGURE.Transport.Constraint.Intertwining.Example.flip,
  SHIGURE.Transport.Constraint.Intertwining.Example.sign_state,
  SHIGURE.Transport.Constraint.Intertwining.Example.doubled_id,
  SHIGURE.Transport.Constraint.Intertwining.Example.doubled_mod_two_id,
  SHIGURE.Transport.Constraint.Intertwining.Example.not_preserving,
  SHIGURE.Transport.Constraint.Intertwining.Example.flip_fails,
  SHIGURE.Transport.Constraint.Intertwining.Example.flip_not_matches,
  SHIGURE.Transport.Constraint.Intertwining.square_iff,
  SHIGURE.Transport.Constraint.Intertwining.unit_restriction,
  SHIGURE.Transport.Constraint.Intertwining.graph_iff_exists_vertexHom,
  SHIGURE.Transport.Constraint.Intertwining.units,
  SHIGURE.Transport.Constraint.Intertwining.units_of_valid,
  SHIGURE.Transport.Constraint.Intertwining.Corresponds,
  SHIGURE.Transport.Constraint.Intertwining.invariant,
  SHIGURE.Transport.Constraint.Intertwining.units_iff,
  SHIGURE.Transport.Constraint.Intertwining.corresponds_of_invariant,
  SHIGURE.Transport.Constraint.Intertwining.corresponds_iff,
  SHIGURE.Transport.Constraint.Intertwining.corresponds_normal,
  SHIGURE.Transport.Constraint.Intertwining.corresponds_id,
  SHIGURE.Transport.Constraint.Intertwining.corresponds_trans,
  SHIGURE.Transport.Constraint.Intertwining.corresponds_symm,
  SHIGURE.Transport.Constraint.Intertwining.corresponds_map
]

end SHIGURE.AxiomAudit.Part5Intertwining

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Intertwining
