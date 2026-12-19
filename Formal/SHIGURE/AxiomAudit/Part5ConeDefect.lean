import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.ConeComparison
import Formal.SHIGURE.Part5.Diagnostics.ConeCoordinates
import Formal.SHIGURE.Part5.Diagnostics.ConeDelta
import Formal.SHIGURE.Part5.Diagnostics.ConeLong
import Formal.SHIGURE.Part5.Diagnostics.ConeLow
import Formal.SHIGURE.Part5.Diagnostics.ConeProduct
import Formal.SHIGURE.Part5.Diagnostics.ConeSequence
import Formal.SHIGURE.Part5.Diagnostics.ConeShorten
import Formal.SHIGURE.Part5.Diagnostics.ConeTest
import Formal.SHIGURE.Part5.Diagnostics.DefectComparison
import Formal.SHIGURE.Part5.Diagnostics.DefectDimension
import Formal.SHIGURE.Part5.Diagnostics.DefectExact
import Formal.SHIGURE.Part5.Diagnostics.DefectExample
import Formal.SHIGURE.Part5.Diagnostics.DefectExampleRank
import Formal.SHIGURE.Part5.Diagnostics.DefectFinite
import Formal.SHIGURE.Part5.Diagnostics.DefectInduced
import Formal.SHIGURE.Part5.Diagnostics.DefectIso
import Formal.SHIGURE.Part5.Diagnostics.DefectLabels
import Formal.SHIGURE.Part5.Diagnostics.DefectNatural
import Formal.SHIGURE.Part5.Diagnostics.DefectRepresentative
import Formal.SHIGURE.Part5.Diagnostics.DefectSix
import Formal.SHIGURE.Part5.Diagnostics.DefectSupport

/-! # 第16章 §16.2 の写像錐と相殺の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ConeDefect

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Input.comparison_short,
  SHIGURE.Diagnostic.Input.labels_short,
  SHIGURE.Diagnostic.Input.support_short,
  SHIGURE.Diagnostic.Cone.coordinates_hom_fst,
  SHIGURE.Diagnostic.Cone.coordinates_hom_snd,
  SHIGURE.Diagnostic.Cone.inr_f_coordinates_hom,
  SHIGURE.Diagnostic.Cone.coordinates_hom_snd_eq_proj_f,
  SHIGURE.Diagnostic.Cone.d_coordinates_hom_fst,
  SHIGURE.Diagnostic.Cone.d_coordinates_hom_snd,
  SHIGURE.Diagnostic.Cone.shiftH,
  SHIGURE.Diagnostic.Cone.homologyπ_shiftH_inv,
  SHIGURE.Diagnostic.Cone.delta_eq,
  SHIGURE.Diagnostic.Cone.long_exact₁,
  SHIGURE.Diagnostic.Cone.long_exact₂,
  SHIGURE.Diagnostic.Cone.long_exact₃,
  SHIGURE.Diagnostic.Cone.low,
  SHIGURE.Diagnostic.Cone.low_short,
  SHIGURE.Diagnostic.Cone.low_left,
  SHIGURE.Diagnostic.Cone.low_middle,
  SHIGURE.Diagnostic.Cone.low_right,
  SHIGURE.Diagnostic.Cone.π_low_f,
  SHIGURE.Diagnostic.Cone.low_g_ι,
  SHIGURE.Diagnostic.Cone.low_zero_one,
  SHIGURE.Diagnostic.Cone.prodEquiv,
  SHIGURE.Diagnostic.Cone.prodEquiv_apply,
  SHIGURE.Diagnostic.Cone.prodEquiv_inr,
  SHIGURE.Diagnostic.Cone.proj_f_apply,
  SHIGURE.Diagnostic.Cone.proj_f_prodEquiv_symm,
  SHIGURE.Diagnostic.Cone.prodEquiv_d,
  SHIGURE.Diagnostic.Cone.prodEquiv_d_symm,
  SHIGURE.Diagnostic.Cone.proj,
  SHIGURE.Diagnostic.Cone.sequence,
  SHIGURE.Diagnostic.Cone.split,
  SHIGURE.Diagnostic.Cone.short,
  SHIGURE.Diagnostic.Cone.coordinates,
  SHIGURE.Diagnostic.Cone.reduced,
  SHIGURE.Diagnostic.Cone.π_reduced_f,
  SHIGURE.Diagnostic.Cone.reduced_g_ι,
  SHIGURE.Diagnostic.Cone.reduced_short,
  SHIGURE.Diagnostic.Cone.cross,
  SHIGURE.Diagnostic.Cone.cross_eq,
  SHIGURE.Diagnostic.Cone.test,
  SHIGURE.Diagnostic.Cone.test_short,
  SHIGURE.Diagnostic.Cone.test_period,
  SHIGURE.Diagnostic.Cone.zero_period,
  SHIGURE.Diagnostic.Input.oneMap_thenMap,
  SHIGURE.Diagnostic.Input.comparison_six,
  SHIGURE.Diagnostic.Defect.finrank_ker_comp_add_rank,
  SHIGURE.Diagnostic.Defect.finrank_coker_comp_add_rank,
  SHIGURE.Diagnostic.Defect.defect_comp_add_rank,
  SHIGURE.Diagnostic.Defect.includeKer_injective,
  SHIGURE.Diagnostic.Defect.range_includeKer_eq_ker_restrictKer,
  SHIGURE.Diagnostic.Defect.range_restrictKer_eq_ker_cancel,
  SHIGURE.Diagnostic.Defect.range_cancel_eq_ker_push,
  SHIGURE.Diagnostic.Defect.range_push_eq_ker_project,
  SHIGURE.Diagnostic.Defect.project_surjective,
  SHIGURE.Diagnostic.Defect.six_term_exact,
  SHIGURE.Diagnostic.Defect.Example.ZeroSpace,
  SHIGURE.Diagnostic.Defect.Example.first,
  SHIGURE.Diagnostic.Defect.Example.last,
  SHIGURE.Diagnostic.Defect.Example.source,
  SHIGURE.Diagnostic.Defect.Example.target,
  SHIGURE.Diagnostic.Defect.Example.cancel_id,
  SHIGURE.Diagnostic.Defect.Example.cancels_one,
  SHIGURE.Diagnostic.Defect.Example.cancel_ne_zero,
  SHIGURE.Diagnostic.Defect.Example.defect_first,
  SHIGURE.Diagnostic.Defect.Example.defect_last,
  SHIGURE.Diagnostic.Defect.Example.defect_comp,
  SHIGURE.Diagnostic.Defect.Example.rank_eq_one,
  SHIGURE.Diagnostic.Defect.Example.bijective_comp_and_neither_bijective,
  SHIGURE.Diagnostic.Defect.Example.defect_comp_zero_and_neither_zero,
  SHIGURE.Diagnostic.Input.finite_homology,
  SHIGURE.Diagnostic.Input.finite_H,
  SHIGURE.Diagnostic.Input.finite_labels_H,
  SHIGURE.Diagnostic.Defect.oneMap,
  SHIGURE.Diagnostic.Defect.oneMap_comp,
  SHIGURE.Diagnostic.Defect.oneMap_square,
  SHIGURE.Diagnostic.Defect.induced_six,
  SHIGURE.Diagnostic.Defect.bijective_two_out_of_three,
  SHIGURE.Diagnostic.Defect.defect_eq_zero_iff_bijective,
  SHIGURE.Diagnostic.Defect.defect_zero_two_out_of_three,
  SHIGURE.Diagnostic.Input.component_thenMap,
  SHIGURE.Diagnostic.Input.comparisonLabels_thenMap,
  SHIGURE.Diagnostic.Input.oneMap_restrictLabels,
  SHIGURE.Diagnostic.Input.oneMap_comparisonLabels_thenMap,
  SHIGURE.Diagnostic.Input.comparisonLabels_six,
  SHIGURE.Diagnostic.Input.comparisonLabels_six_natural,
  SHIGURE.Diagnostic.Defect.mapKer,
  SHIGURE.Diagnostic.Defect.mapCoker,
  SHIGURE.Diagnostic.Defect.mapKer_val,
  SHIGURE.Diagnostic.Defect.mapCoker_apply,
  SHIGURE.Diagnostic.Defect.comp_square,
  SHIGURE.Diagnostic.Defect.six_natural,
  SHIGURE.Diagnostic.Defect.classOf_mem_ker_iff,
  SHIGURE.Diagnostic.Defect.homologyMap_classOf_eq_iff,
  SHIGURE.Diagnostic.Defect.classOf_mem_range_iff,
  SHIGURE.Diagnostic.Defect.cancel_classOf_eq_zero_iff,
  SHIGURE.Diagnostic.Defect.Coker,
  SHIGURE.Diagnostic.Defect.includeKer,
  SHIGURE.Diagnostic.Defect.restrictKer,
  SHIGURE.Diagnostic.Defect.cancel,
  SHIGURE.Diagnostic.Defect.push,
  SHIGURE.Diagnostic.Defect.project,
  SHIGURE.Diagnostic.Defect.includeKer_val,
  SHIGURE.Diagnostic.Defect.restrictKer_val,
  SHIGURE.Diagnostic.Defect.cancel_apply,
  SHIGURE.Diagnostic.Defect.push_apply,
  SHIGURE.Diagnostic.Defect.project_apply,
  SHIGURE.Diagnostic.Defect.defect,
  SHIGURE.Diagnostic.Defect.rank,
  SHIGURE.Diagnostic.Input.oneMap_restrictSupport,
  SHIGURE.Diagnostic.Input.oneMap_restrictSupportOfSubset,
  SHIGURE.Diagnostic.Input.oneMap_thenMap_restrictSupport,
  SHIGURE.Diagnostic.Input.comparison_six_restrictSupport,
  SHIGURE.Diagnostic.Input.comparison_six_natural_restrictSupportOfSubset
]

end SHIGURE.AxiomAudit.Part5ConeDefect

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ConeDefect
