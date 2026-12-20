import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.RepairAll
import Formal.SHIGURE.Part5.Arithmetic.RepairFiber
import Formal.SHIGURE.Part5.Arithmetic.RepairPrimitive
import Formal.SHIGURE.Part5.Arithmetic.RepairRead
import Formal.SHIGURE.Part5.Arithmetic.RepairSpecified
import Formal.SHIGURE.Part5.Geometry.RootPartition
import Formal.SHIGURE.Part5.Numbering.NumberDiscriminant
import Formal.SHIGURE.Part5.Transport.AllLiftsConditional
import Formal.SHIGURE.Part5.Transport.AllLiftsConditionalTest
import Formal.SHIGURE.Part5.Transport.ApplyHolonomy
import Formal.SHIGURE.Part5.Transport.MarkedFixed
import Formal.SHIGURE.Part5.Transport.PartialTransport
import Formal.SHIGURE.Part5.Transport.PartialTransportTest

/-! # 第V部の輸送・正規化・修復と根の適用の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Applications

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Integral.mono_two_iff_reflects,
  SHIGURE.Ariadne.Integral.compare_all_iff,
  SHIGURE.Ariadne.Integral.blockDefect,
  SHIGURE.Ariadne.Integral.blockDefect_closed,
  SHIGURE.Ariadne.Integral.blockTarget,
  SHIGURE.Ariadne.Integral.blockTarget_value,
  SHIGURE.Ariadne.Integral.blockCocycle,
  SHIGURE.Ariadne.Integral.blockCocycle_val,
  SHIGURE.Ariadne.Integral.block_fiber_nonempty_iff,
  SHIGURE.Ariadne.Integral.blockFiberPairs,
  SHIGURE.Ariadne.Integral.block_class_zero_iff,
  SHIGURE.Ariadne.Integral.blockFiberPairs_val,
  SHIGURE.Ariadne.Integral.blockFiberLabels,
  SHIGURE.Ariadne.Integral.blockFiberLabels_read,
  SHIGURE.Ariadne.Integral.blockFiberLabels_comp,
  SHIGURE.Ariadne.Integral.blockFiberTorsor,
  SHIGURE.Ariadne.Integral.blockFiberTorsor_vadd,
  SHIGURE.Ariadne.Integral.blockFiberAutEquiv,
  SHIGURE.Ariadne.Integral.blockFiberAutEquiv_symm_label,
  SHIGURE.Ariadne.Integral.native_all_iff_projection,
  SHIGURE.Ariadne.Integral.nativeBlock,
  SHIGURE.Ariadne.Integral.nativeBlock_coordinates,
  SHIGURE.Ariadne.Integral.readAt,
  SHIGURE.Ariadne.Integral.readAt_map,
  SHIGURE.Ariadne.Integral.readAt_d,
  SHIGURE.Ariadne.Integral.native_block_class_zero_iff,
  SHIGURE.FiniteRoot.sectionIdempotents,
  SHIGURE.FiniteRoot.basicOpen_sectionIdempotents,
  SHIGURE.FiniteRoot.basicOpen_map_sectionIdempotents,
  SHIGURE.FiniteRoot.lift_sectionIdempotents_eq_one_iff,
  SHIGURE.Diagnostic.Numbering.isUnit_derivative_map_of_isUnit_discr,
  SHIGURE.Diagnostic.Numbering.finite_etale_of_isUnit_discr,
  SHIGURE.Diagnostic.Numbering.discrLocalIso,
  SHIGURE.Transport.Lifting.conditionalLift,
  SHIGURE.Transport.Lifting.conditionalLift_fst_fst,
  SHIGURE.Transport.Lifting.conditionalLift_fst_iso,
  SHIGURE.Transport.Lifting.conditionalLift_snd_as_coe,
  SHIGURE.Transport.Lifting.conditionalLift_isIso_iff,
  SHIGURE.Transport.Lifting.conditionalLift_value,
  SHIGURE.Transport.Lifting.exists_conditionalLift_iff,
  SHIGURE.Transport.Lifting.conditionalLiftHomEquiv,
  SHIGURE.Transport.Lifting.conditionalLiftHomEquiv_apply_val,
  SHIGURE.Transport.Lifting.conditionalLiftHomEquiv_symm_apply_fst_fst,
  SHIGURE.Transport.Lifting.conditionalLift_comparison,
  SHIGURE.Transport.Lifting.Two.arrowRecord,
  SHIGURE.Transport.Lifting.Two.conditional_collapse,
  SHIGURE.Transport.Lifting.liftProjectionEquiv,
  SHIGURE.Transport.Lifting.liftProjectionEquiv_apply,
  SHIGURE.Transport.Lifting.projectionRootEquiv,
  SHIGURE.Transport.Lifting.projectionRootEquiv_liftProjectionEquiv,
  SHIGURE.Transport.Lifting.mem_map_projection_iff,
  SHIGURE.Transport.Lifting.comap_projection_eq_iff,
  SHIGURE.Transport.Lifting.projectionRootEquiv_smul,
  SHIGURE.Transport.Lifting.existsUnique_rightTranslate_roots,
  SHIGURE.Transport.Normalization.Marked.restrictDiagram,
  SHIGURE.Transport.Normalization.Marked.fixedRecords,
  SHIGURE.Transport.Normalization.Marked.fixedRecords_obj_fst,
  SHIGURE.Transport.Normalization.Marked.fixedRecords_obj_iso,
  SHIGURE.Transport.Normalization.Marked.fixedRecords_map_fst,
  SHIGURE.Transport.Normalization.Marked.normalizeFixed,
  SHIGURE.Transport.Normalization.Marked.normalizeFixed_hom_app,
  SHIGURE.Transport.Normalization.Marked.normalizeFixed_edge,
  SHIGURE.Transport.Normalization.Marked.normalizeFixed_map_edge,
  SHIGURE.Transport.Normalization.Marked.normalizeFixed_naturality,
  SHIGURE.Transport.Normalization.Marked.normalizeSolutions,
  SHIGURE.Transport.Normalization.Marked.normalizeSolutions_fixed,
  SHIGURE.Transport.Normalization.Marked.normalizeSolutions_eval,
  SHIGURE.Transport.Normalization.Marked.normalizeSolutions_map,
  SHIGURE.LinearDomain.imageSystem,
  SHIGURE.LinearDomain.imageSystem_domain,
  SHIGURE.LinearDomain.imageSystem_get,
  SHIGURE.LinearDomain.exists_image_repair_iff,
  SHIGURE.LinearDomain.image_repair_domain,
  SHIGURE.LinearDomain.image_repair_get,
  SHIGURE.LinearDomain.even_repair_contrast
]

end SHIGURE.AxiomAudit.Part5Applications

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Applications
