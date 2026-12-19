import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.EndpointClass
import Formal.SHIGURE.Part5.Transport.EndpointConj
import Formal.SHIGURE.Part5.Transport.EndpointKernel
import Formal.SHIGURE.Part5.Transport.EndpointMarked
import Formal.SHIGURE.Part5.Transport.EndpointNormalization
import Formal.SHIGURE.Part5.Transport.EndpointQuotient
import Formal.SHIGURE.Part5.Transport.EndpointRelabel
import Formal.SHIGURE.Part5.Transport.EndpointSix
import Formal.SHIGURE.Part5.Transport.EndpointTest
import Formal.SHIGURE.Part5.Transport.EndpointThree
import Formal.SHIGURE.Part5.Transport.TagAction
import Formal.SHIGURE.Part5.Transport.TagChange
import Formal.SHIGURE.Part5.Transport.TagComponents
import Formal.SHIGURE.Part5.Transport.TagModel
import Formal.SHIGURE.Part5.Transport.TagNatural

/-! # 定理15.12 と例15.13の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Endpoint

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Endpoint.ker_project,
  SHIGURE.Transport.Endpoint.pairEquiv,
  SHIGURE.Transport.Endpoint.pairEquiv_val,
  SHIGURE.Transport.Endpoint.pairEquiv_mem,
  SHIGURE.Transport.Endpoint.classify,
  SHIGURE.Transport.Endpoint.classify_apply,
  SHIGURE.Transport.Endpoint.classify_symm_apply,
  SHIGURE.Transport.Endpoint.classify_basepoint,
  SHIGURE.Transport.Endpoint.singleton_iff,
  SHIGURE.Transport.Endpoint.mapAut_conj,
  SHIGURE.Transport.Endpoint.map_invisible,
  SHIGURE.Transport.Endpoint.transport,
  SHIGURE.Transport.Endpoint.transport_val,
  SHIGURE.Transport.Endpoint.transport_hom,
  SHIGURE.Transport.Endpoint.compatible_eq_graph,
  SHIGURE.Transport.Endpoint.invisible,
  SHIGURE.Transport.Endpoint.project,
  SHIGURE.Transport.Endpoint.project_apply,
  SHIGURE.Transport.Endpoint.Pair,
  SHIGURE.Transport.Endpoint.compatible,
  SHIGURE.Transport.Endpoint.mem_compatible,
  SHIGURE.Transport.Endpoint.markedPair,
  SHIGURE.Transport.Endpoint.markedPair_val,
  SHIGURE.Transport.Endpoint.markedCompatible,
  SHIGURE.Transport.Endpoint.liftKernel,
  SHIGURE.Transport.Endpoint.liftKernel_val,
  SHIGURE.Transport.Endpoint.markedPair_mem,
  SHIGURE.Transport.Endpoint.comparison_isIso,
  SHIGURE.Transport.Endpoint.centralKernel,
  SHIGURE.Transport.Endpoint.centralKernel_val,
  SHIGURE.Transport.Endpoint.markedClassify,
  SHIGURE.Transport.Endpoint.markedClassify_apply,
  SHIGURE.Transport.Endpoint.markedClassify_basepoint,
  SHIGURE.Transport.Endpoint.graph_mk_eq_iff,
  SHIGURE.Transport.Endpoint.graphQuotient,
  SHIGURE.Transport.Endpoint.graphQuotient_apply,
  SHIGURE.Transport.Endpoint.graphQuotient_symm_apply,
  SHIGURE.Transport.Endpoint.graphQuotient_basepoint,
  SHIGURE.Transport.Endpoint.relabel,
  SHIGURE.Transport.Endpoint.relabel_apply,
  SHIGURE.Transport.Endpoint.Three.permutations,
  SHIGURE.Transport.Endpoint.Three.permutations_basepoint,
  SHIGURE.Transport.Endpoint.Three.card_classes,
  SHIGURE.Transport.Endpoint.exchange,
  SHIGURE.Transport.Endpoint.exchange_both,
  SHIGURE.Transport.Endpoint.exchange_one,
  SHIGURE.Transport.Endpoint.exchange_class,
  SHIGURE.Transport.Endpoint.Three.observe,
  SHIGURE.Transport.Endpoint.Three.preserves,
  SHIGURE.Transport.Endpoint.Three.invisible_eq_top,
  SHIGURE.Transport.Endpoint.Three.kernelEquiv,
  SHIGURE.Transport.Endpoint.Three.kernelEquiv_apply,
  SHIGURE.Transport.Endpoint.Three.kernelEquiv_symm_apply,
  SHIGURE.Transport.Endpoint.Three.pairEquiv,
  SHIGURE.Transport.Endpoint.Three.pairEquiv_apply,
  SHIGURE.Transport.Endpoint.Three.mem_compatible_iff,
  SHIGURE.Transport.Endpoint.Three.map_compatible,
  SHIGURE.Transport.Endpoint.Three.cycle,
  SHIGURE.Transport.Endpoint.Three.swap,
  SHIGURE.Transport.Endpoint.Three.conjugate_ne_swap,
  SHIGURE.Transport.Endpoint.Three.conjugate_not_mem,
  SHIGURE.Transport.Endpoint.Three.not_normal,
  SHIGURE.Transport.Tag.Changes,
  SHIGURE.Transport.Tag.cases_changes,
  SHIGURE.Transport.Tag.action,
  SHIGURE.Transport.Tag.diagram,
  SHIGURE.Transport.Tag.diagram_obj,
  SHIGURE.Transport.Tag.diagram_change,
  SHIGURE.Transport.Tag.act_vertex,
  SHIGURE.Transport.Tag.act_edge,
  SHIGURE.Transport.Tag.d,
  SHIGURE.Transport.Tag.h,
  SHIGURE.Transport.Tag.d_idem,
  SHIGURE.Transport.Tag.h_twice,
  SHIGURE.Transport.Tag.swap,
  SHIGURE.Transport.Tag.sample,
  SHIGURE.Transport.Tag.normalize_first,
  SHIGURE.Transport.Tag.swap_first,
  SHIGURE.Transport.Tag.not_commute,
  SHIGURE.Transport.Tag.card_vertices,
  SHIGURE.Transport.Tag.card_edges,
  SHIGURE.Transport.Tag.source,
  SHIGURE.Transport.Tag.target,
  SHIGURE.Transport.Tag.observe_apply,
  SHIGURE.Transport.Tag.swap_hom,
  SHIGURE.Transport.Tag.normalized_swap,
  SHIGURE.Transport.Tag.symbols,
  SHIGURE.Transport.Tag.theory,
  SHIGURE.Transport.Tag.Edge,
  SHIGURE.Transport.Tag.carrier,
  SHIGURE.Transport.Tag.data,
  SHIGURE.Transport.Tag.model,
  SHIGURE.Transport.Tag.observation,
  SHIGURE.Transport.Tag.preserves,
  SHIGURE.Transport.Tag.act,
  SHIGURE.Transport.Tag.h_ne_id,
  SHIGURE.Transport.Tag.diagram_map_cases,
  SHIGURE.Transport.Tag.exists_natTrans_iff,
  SHIGURE.Transport.Tag.d_pointwise_idempotent,
  SHIGURE.Transport.Tag.not_exists_natTrans_d,
  SHIGURE.Transport.Tag.exists_natTrans_h
]

end SHIGURE.AxiomAudit.Part5Endpoint

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Endpoint
