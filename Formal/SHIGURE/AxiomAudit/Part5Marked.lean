import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.Marked
import Formal.SHIGURE.Part5.Transport.MarkedAut
import Formal.SHIGURE.Part5.Transport.MarkedDelta
import Formal.SHIGURE.Part5.Transport.MarkedExample
import Formal.SHIGURE.Part5.Transport.MarkedFiber
import Formal.SHIGURE.Part5.Transport.MarkedGroup
import Formal.SHIGURE.Part5.Transport.MarkedGroupExample
import Formal.SHIGURE.Part5.Transport.MarkedImage
import Formal.SHIGURE.Part5.Transport.MarkedNatural
import Formal.SHIGURE.Part5.Transport.MarkedPair
import Formal.SHIGURE.Part5.Transport.MarkedPreserve
import Formal.SHIGURE.Part5.Transport.MarkedSquare
import Formal.SHIGURE.Part5.Transport.MarkedTrivial

/-! # 第15章 §15.3–15.4　比較を保つ変更と正規化の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Marked

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Normalization.Marked,
  SHIGURE.Transport.Normalization.Marked.Hom,
  SHIGURE.Transport.Normalization.Marked.category,
  SHIGURE.Transport.Normalization.Marked.hom_ext,
  SHIGURE.Transport.Normalization.Marked.id_f,
  SHIGURE.Transport.Normalization.Marked.comp_f,
  SHIGURE.Transport.Normalization.Marked.underlying,
  SHIGURE.Transport.Normalization.Marked.Comparison,
  SHIGURE.Transport.Normalization.Marked.forget,
  SHIGURE.Transport.Normalization.Marked.centralEquiv,
  SHIGURE.Transport.Normalization.Marked.centralEquiv_hom_f,
  SHIGURE.Transport.Normalization.Marked.centralEquiv_symm_hom,
  SHIGURE.Transport.Normalization.Marked.endpoint,
  SHIGURE.Transport.Normalization.Marked.endpoint_hom_f,
  SHIGURE.Transport.Normalization.Marked.endpoint_inv_f,
  SHIGURE.Transport.Normalization.Marked.project,
  SHIGURE.Transport.Normalization.Marked.project_apply,
  SHIGURE.Transport.Normalization.Marked.Triple.pair_aut_eq_one_or_exchange,
  SHIGURE.Transport.Normalization.Marked.Triple.observed_second_eq_one_or_exchange,
  SHIGURE.Transport.Normalization.Marked.Triple.observedEquivZMod,
  SHIGURE.Transport.Normalization.Marked.Triple.observedEquivZMod_exchange,
  SHIGURE.Transport.Normalization.Marked.Triple.zero,
  SHIGURE.Transport.Normalization.Marked.Triple.preserves,
  SHIGURE.Transport.Normalization.Marked.Triple.swap,
  SHIGURE.Transport.Normalization.Marked.Triple.not_commute,
  SHIGURE.Transport.Normalization.Marked.Triple.comparison,
  SHIGURE.Transport.Normalization.Marked.Triple.changeBoth,
  SHIGURE.Transport.Normalization.Marked.Triple.invisible,
  SHIGURE.Transport.Normalization.Marked.Triple.incompatible,
  SHIGURE.Transport.Normalization.Marked.Triple.not_reflects,
  SHIGURE.Transport.Normalization.Marked.Triple.image_aut_eq_one,
  SHIGURE.Transport.Normalization.Marked.Triple.image_eq_one,
  SHIGURE.Transport.Normalization.Marked.Triple.projectCompatible_surjective,
  SHIGURE.Transport.Normalization.Marked.Triple.central_eq_one_or_tau,
  SHIGURE.Transport.Normalization.Marked.Triple.compatible_eq_one_or_both,
  SHIGURE.Transport.Normalization.Marked.Triple.identityLift,
  SHIGURE.Transport.Normalization.Marked.Triple.swapLift,
  SHIGURE.Transport.Normalization.Marked.Triple.identityLift_ne_swapLift,
  SHIGURE.Transport.Normalization.Marked.Triple.lift_eq_identity_or_swap,
  SHIGURE.Transport.Normalization.Marked.Triple.swapKernel,
  SHIGURE.Transport.Normalization.Marked.Triple.swapKernel_interchanges,
  SHIGURE.Transport.Normalization.Marked.inv_square,
  SHIGURE.Transport.Normalization.Marked.preserving,
  SHIGURE.Transport.Normalization.Marked.mem_preserving,
  SHIGURE.Transport.Normalization.Marked.central,
  SHIGURE.Transport.Normalization.Marked.mem_central,
  SHIGURE.Transport.Normalization.Marked.G,
  SHIGURE.Transport.Normalization.Marked.Q,
  SHIGURE.Transport.Normalization.Marked.compatible,
  SHIGURE.Transport.Normalization.Marked.observed,
  SHIGURE.Transport.Normalization.Marked.mem_compatible,
  SHIGURE.Transport.Normalization.Marked.mem_observed,
  SHIGURE.Transport.Normalization.Marked.Triple.swap_twice,
  SHIGURE.Transport.Normalization.Marked.Triple.tau,
  SHIGURE.Transport.Normalization.Marked.Triple.tau_hom,
  SHIGURE.Transport.Normalization.Marked.Triple.both,
  SHIGURE.Transport.Normalization.Marked.Triple.fails,
  SHIGURE.Transport.Normalization.Marked.Triple.in_kernel,
  SHIGURE.Transport.Normalization.Marked.Triple.after_project,
  SHIGURE.Transport.Normalization.Marked.compress,
  SHIGURE.Transport.Normalization.Marked.compress_f,
  SHIGURE.Transport.Normalization.Marked.compress_target,
  SHIGURE.Transport.Normalization.Marked.compress_source,
  SHIGURE.Transport.Normalization.Marked.observe,
  SHIGURE.Transport.Normalization.Marked.normalize,
  SHIGURE.Transport.Normalization.Marked.compress_square_iff,
  SHIGURE.Transport.Normalization.Marked.diagram,
  SHIGURE.Transport.Normalization.Marked.induced_app,
  SHIGURE.Transport.Normalization.Marked.diagramComparison,
  SHIGURE.Transport.Normalization.Marked.naturalImageIso,
  SHIGURE.Transport.Normalization.Marked.naturalImageIso_app,
  SHIGURE.Transport.Normalization.Marked.naturalImageIso_hom_app_f,
  SHIGURE.Transport.Normalization.Marked.naturalImageIso_inv_app_f,
  SHIGURE.Transport.Normalization.Marked.normalize_diagramComparison_app,
  SHIGURE.Transport.Normalization.Marked.Triple.pair,
  SHIGURE.Transport.Normalization.Marked.Triple.second,
  SHIGURE.Transport.Normalization.Marked.Triple.flip,
  SHIGURE.Transport.Normalization.Marked.Triple.flip_twice,
  SHIGURE.Transport.Normalization.Marked.Triple.exchange,
  SHIGURE.Transport.Normalization.Marked.Triple.exchange_ne,
  SHIGURE.Transport.Normalization.Marked.Triple.second_id,
  SHIGURE.Transport.Normalization.Marked.Triple.exchange_mem,
  SHIGURE.Transport.Normalization.Marked.Triple.exchange_left,
  SHIGURE.Transport.Normalization.Marked.map_project_le_observed,
  SHIGURE.Transport.Normalization.Marked.projectCompatible,
  SHIGURE.Transport.Normalization.Marked.projectCompatible_apply,
  SHIGURE.Transport.Normalization.Marked.projectCompatible_ker,
  SHIGURE.Transport.Normalization.Marked.reflection_iff,
  SHIGURE.Transport.Normalization.Marked.exists_projectCompatible_eq_iff,
  SHIGURE.Transport.Normalization.Marked.Comparison.mk,
  SHIGURE.Transport.Normalization.Marked.Comparison.mk_eta,
  SHIGURE.Transport.Normalization.Marked.Comparison.homMk,
  SHIGURE.Transport.Normalization.Marked.Comparison.comm,
  SHIGURE.Transport.Normalization.Marked.Comparison.homMk_eta,
  SHIGURE.Transport.Normalization.Marked.forget_obj,
  SHIGURE.Transport.Normalization.Marked.forget_map_left,
  SHIGURE.Transport.Normalization.Marked.forget_map_right,
  SHIGURE.Transport.Normalization.Marked.observe_obj,
  SHIGURE.Transport.Normalization.Marked.observe_map_f,
  SHIGURE.Transport.Normalization.Marked.normalize_obj_left,
  SHIGURE.Transport.Normalization.Marked.normalize_obj_right,
  SHIGURE.Transport.Normalization.Marked.normalize_obj_hom_f,
  SHIGURE.Transport.Normalization.Marked.normalize_map_left_f,
  SHIGURE.Transport.Normalization.Marked.normalize_map_right_f,
  SHIGURE.Transport.Normalization.Marked.Triple.central_pair_eq_bot,
  SHIGURE.Transport.Normalization.Marked.Triple.second_G_subsingleton,
  SHIGURE.Transport.Normalization.Marked.Triple.compatible_second_eq_bot,
  SHIGURE.Transport.Normalization.Marked.Triple.second_reflection,
  SHIGURE.Transport.Normalization.Marked.Triple.second_reflection_conditions,
  SHIGURE.Transport.Normalization.Marked.Triple.exchange_not_mem_range,
  SHIGURE.Transport.Normalization.Marked.Triple.exchange_no_lift,
  SHIGURE.Transport.Normalization.Marked.Triple.second_not_surjective
]

end SHIGURE.AxiomAudit.Part5Marked

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Marked
