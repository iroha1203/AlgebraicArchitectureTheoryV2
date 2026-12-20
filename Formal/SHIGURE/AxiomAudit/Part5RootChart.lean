import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.CellChange
import Formal.SHIGURE.Part5.Geometry.CellDifferential
import Formal.SHIGURE.Part5.Geometry.CellTerm
import Formal.SHIGURE.Part5.Geometry.EtaleAdditive
import Formal.SHIGURE.Part5.Geometry.RootBase
import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootProduct
import Formal.SHIGURE.Part5.Geometry.RootProductChange
import Formal.SHIGURE.Part5.Geometry.RootProductTest
import Formal.SHIGURE.Part5.Geometry.RootSystem
import Formal.SHIGURE.Part5.Geometry.RootSystemChange
import Formal.SHIGURE.Part5.Geometry.RootTransition
import Formal.SHIGURE.Part5.Geometry.RootTransitionComp
import Formal.SHIGURE.Part5.Geometry.ScalarCocycle
import Formal.SHIGURE.Part5.Geometry.ScalarCommon
import Formal.SHIGURE.Part5.Geometry.ScalarGlobal
import Formal.SHIGURE.Part5.Geometry.ScalarGlue
import Formal.SHIGURE.Part5.Geometry.ScalarOverlap
import Formal.SHIGURE.Part5.Geometry.ScalarRealization
import Formal.SHIGURE.Part5.Geometry.ScalarRegular
import Formal.SHIGURE.Part5.Geometry.ScalarTrace
import Formal.SHIGURE.Part5.Geometry.ScalarTraceChange
import Formal.SHIGURE.Part5.Geometry.CellComposition
import Formal.SHIGURE.Part5.Geometry.EtaleAboveComp
import Formal.SHIGURE.Part5.Geometry.EtaleAdjunctionComp
import Formal.SHIGURE.Part5.Geometry.EtaleCompareComp
import Formal.SHIGURE.Part5.Geometry.RootCompositionIso
import Formal.SHIGURE.Part5.Geometry.ScalarChartMap
import Formal.SHIGURE.Part5.Geometry.ScalarChartPath
import Formal.SHIGURE.Part5.Geometry.ScalarComparePaths
import Formal.SHIGURE.Part5.Geometry.ScalarComplexPath
import Formal.SHIGURE.Part5.Geometry.ScalarDescent
import Formal.SHIGURE.Part5.Geometry.ScalarOverlapComp
import Formal.SHIGURE.Part5.Geometry.ScalarRestriction

/-! # 構成16.8 と付録D.2 の根の層と診断複体の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5RootChart

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.CellSheaf.termIso,
  SHIGURE.Diagnostic.CellSheaf.termIso_hom_proj,
  SHIGURE.Diagnostic.CellSheaf.termIso_hom_read,
  SHIGURE.Diagnostic.CellSheaf.termIso_hom_d₀,
  SHIGURE.Diagnostic.CellSheaf.termIso_hom_d₁,
  SHIGURE.Diagnostic.CellSheaf.complexIso,
  SHIGURE.Diagnostic.CellSheaf.complexIso_hom_f_zero_proj,
  SHIGURE.Diagnostic.CellSheaf.complexIso_hom_f_one_proj,
  SHIGURE.Diagnostic.CellSheaf.complexIso_hom_f_two_proj,
  SHIGURE.Diagnostic.CellSheaf.d₀,
  SHIGURE.Diagnostic.CellSheaf.d₁,
  SHIGURE.Diagnostic.CellSheaf.d₀_proj,
  SHIGURE.Diagnostic.CellSheaf.d₁_proj,
  SHIGURE.Diagnostic.CellSheaf.d₀_read,
  SHIGURE.Diagnostic.CellSheaf.d₀_d₁,
  SHIGURE.Diagnostic.CellSheaf.short,
  SHIGURE.Diagnostic.CellSheaf.complex,
  SHIGURE.Diagnostic.CellSheaf.entries,
  SHIGURE.Diagnostic.CellSheaf.term,
  SHIGURE.Diagnostic.CellSheaf.proj,
  SHIGURE.Diagnostic.CellSheaf.read,
  SHIGURE.Diagnostic.CellSheaf.read_eq,
  SHIGURE.Diagnostic.CellSheaf.read_map,
  SHIGURE.Diagnostic.CellSheaf.read_congr,
  SHIGURE.Diagnostic.CellSheaf.ext,
  SHIGURE.Diagnostic.RootFamily.sheafFiberAdditive,
  SHIGURE.Diagnostic.RootFamily.sheafFiberPreservesZeroMorphisms,
  SHIGURE.Diagnostic.RootFamily.sheafPullbackAdditive,
  SHIGURE.Diagnostic.RootFamily.scheme,
  SHIGURE.Diagnostic.RootFamily.display,
  SHIGURE.Diagnostic.RootFamily.toModel,
  SHIGURE.Diagnostic.RootFamily.square,
  SHIGURE.Diagnostic.RootFamily.finite_display,
  SHIGURE.Diagnostic.RootFamily.embed,
  SHIGURE.Diagnostic.RootFamily.embed_model,
  SHIGURE.Diagnostic.RootFamily.embed_display,
  SHIGURE.Diagnostic.RootFamily.embed_refl,
  SHIGURE.Diagnostic.RootFamily.embed_comp,
  SHIGURE.Diagnostic.RootFamily.changeComplexIso,
  SHIGURE.Diagnostic.RootFamily.changeComplexIso_zero,
  SHIGURE.Diagnostic.RootFamily.changeComplexIso_one,
  SHIGURE.Diagnostic.RootFamily.changeComplexIso_two,
  SHIGURE.Diagnostic.RootFamily.product,
  SHIGURE.Diagnostic.RootFamily.product_eq,
  SHIGURE.Diagnostic.RootFamily.product_monic,
  SHIGURE.Diagnostic.RootFamily.product_dvd,
  SHIGURE.Diagnostic.RootFamily.linear,
  SHIGURE.Diagnostic.RootFamily.linear_monic,
  SHIGURE.Diagnostic.RootFamily.product_linear,
  SHIGURE.Diagnostic.RootFamily.scalarComplex,
  SHIGURE.Diagnostic.RootFamily.embed_square,
  SHIGURE.Diagnostic.RootFamily.closed_embed,
  SHIGURE.Diagnostic.RootFamily.product_map,
  SHIGURE.Diagnostic.RootFamily.linear_map,
  SHIGURE.Diagnostic.RootFamily.empty_scalar,
  SHIGURE.Diagnostic.RootFamily.has_scalar,
  SHIGURE.Diagnostic.RootFamily.scalar_d_squared,
  SHIGURE.Diagnostic.RootFamily.system,
  SHIGURE.Diagnostic.RootFamily.system_obj,
  SHIGURE.Diagnostic.RootFamily.system_map,
  SHIGURE.Diagnostic.RootFamily.finiteBiproducts,
  SHIGURE.Diagnostic.RootFamily.complex,
  SHIGURE.Diagnostic.RootFamily.changeSystemIso,
  SHIGURE.Diagnostic.RootFamily.changeSystemIso_hom_app,
  SHIGURE.Diagnostic.RootFamily.transition,
  SHIGURE.Diagnostic.RootFamily.transition_model,
  SHIGURE.Diagnostic.RootFamily.transition_display,
  SHIGURE.Diagnostic.RootFamily.transition_isPullback,
  SHIGURE.Diagnostic.RootFamily.embed_transition,
  SHIGURE.Diagnostic.RootFamily.transition_id,
  SHIGURE.Diagnostic.RootFamily.transition_comp,
  SHIGURE.Diagnostic.Scalar.compareSystems,
  SHIGURE.Diagnostic.Scalar.compareSystems_overlap,
  SHIGURE.Diagnostic.Scalar.compareSystems_cocycle,
  SHIGURE.Diagnostic.Scalar.compareComplexes,
  SHIGURE.Diagnostic.Scalar.compareComplexes_overlap,
  SHIGURE.Diagnostic.Scalar.compareComplexes_cocycle,
  SHIGURE.Diagnostic.Scalar.overlapMap_of_global,
  SHIGURE.Diagnostic.Scalar.common_readings,
  SHIGURE.Diagnostic.Scalar.affineDirectIso,
  SHIGURE.Diagnostic.Scalar.affineDirectIso_inv,
  SHIGURE.Diagnostic.Scalar.affineDirectIso_inv_restriction,
  SHIGURE.Diagnostic.Scalar.existsUnique_glue_affine_diagnostics,
  SHIGURE.Diagnostic.Scalar.existsUnique_glue_readings,
  SHIGURE.Diagnostic.Scalar.existsUnique_glue_affine_readings,
  SHIGURE.Diagnostic.Scalar.exists_affine_chart_map,
  SHIGURE.Diagnostic.Scalar.overlapMap,
  SHIGURE.Diagnostic.Scalar.overlapMap_spec,
  SHIGURE.Diagnostic.Scalar.inverse,
  SHIGURE.Diagnostic.Scalar.overlapSystem,
  SHIGURE.Diagnostic.Scalar.overlapSystem_hom,
  SHIGURE.Diagnostic.Scalar.overlapComplex,
  SHIGURE.Diagnostic.Scalar.AffineReading,
  SHIGURE.Diagnostic.Scalar.AffineReading.eval,
  SHIGURE.Diagnostic.Scalar.AffineReading.baseChange,
  SHIGURE.Diagnostic.Scalar.AffineReading.eval_baseChange,
  SHIGURE.Diagnostic.Scalar.AffineReading.product_map,
  SHIGURE.Diagnostic.Scalar.AffineReading.changeComplexIso,
  SHIGURE.Diagnostic.Scalar.termCoefficient,
  SHIGURE.Diagnostic.Scalar.termComponent,
  SHIGURE.Diagnostic.Scalar.termComponent_eq_aeval,
  SHIGURE.Diagnostic.Scalar.termCoefficient_baseChange,
  SHIGURE.Diagnostic.Scalar.termComponent_baseChange,
  SHIGURE.Diagnostic.Scalar.primitiveTerm,
  SHIGURE.Diagnostic.Scalar.termComponent_primitiveTerm,
  SHIGURE.Diagnostic.Scalar.chartHomOfRealization_termCoefficient,
  SHIGURE.Diagnostic.Scalar.exists_free_split,
  SHIGURE.Diagnostic.Scalar.projectiveTrace,
  SHIGURE.Diagnostic.Scalar.projectiveTrace_eq_split,
  SHIGURE.Diagnostic.Scalar.projectiveTrace_eq_matrix,
  SHIGURE.Diagnostic.Scalar.projectiveTrace_eq_conj_matrix,
  SHIGURE.Diagnostic.Scalar.projectiveTrace_eq_of_iso,
  SHIGURE.Diagnostic.Scalar.affineTrace,
  SHIGURE.Diagnostic.Scalar.affineTrace_iso,
  SHIGURE.Diagnostic.Scalar.finiteLocallyFree_baseChange,
  SHIGURE.Diagnostic.Scalar.projectiveTrace_baseChange,
  SHIGURE.Diagnostic.Scalar.affineEnd_baseChange,
  SHIGURE.Diagnostic.Scalar.affineTrace_baseChange,
  SHIGURE.Diagnostic.CellSheaf.compIso,
  SHIGURE.Diagnostic.CellSheaf.compIso_hom_f,
  SHIGURE.Diagnostic.CellSheaf.termIso_comp,
  SHIGURE.Diagnostic.CellSheaf.complexIso_comp,
  SHIGURE.SmallEtale.changeComp,
  SHIGURE.SmallEtale.changeComp_fst_fst,
  SHIGURE.SmallEtale.compareAbove_comp,
  SHIGURE.SmallEtale.leftComp,
  SHIGURE.SmallEtale.leftComp_eq,
  SHIGURE.SmallEtale.forward,
  SHIGURE.SmallEtale.backward,
  SHIGURE.SmallEtale.inverseAdj,
  SHIGURE.SmallEtale.forwardComp,
  SHIGURE.SmallEtale.backwardComp,
  SHIGURE.SmallEtale.compareAdj_comp,
  SHIGURE.SmallEtale.compare_comp,
  SHIGURE.Diagnostic.RootFamily.changeSystemIso_comp,
  SHIGURE.Diagnostic.RootFamily.changeComplexIso_comp,
  SHIGURE.Diagnostic.Scalar.toChartMap,
  SHIGURE.Diagnostic.Scalar.toChartMap_spec,
  SHIGURE.Diagnostic.Scalar.toChartMap_apply,
  SHIGURE.Diagnostic.Scalar.overlapMap_toChartMap,
  SHIGURE.Diagnostic.Scalar.overlapMap_via,
  SHIGURE.Diagnostic.Scalar.chartSystem,
  SHIGURE.Diagnostic.Scalar.chartComplex,
  SHIGURE.Diagnostic.Scalar.viaChart,
  SHIGURE.Diagnostic.Scalar.viaSystem,
  SHIGURE.Diagnostic.Scalar.globalSystem,
  SHIGURE.Diagnostic.Scalar.globalSystem_eq,
  SHIGURE.Diagnostic.Scalar.chartSystem_comp,
  SHIGURE.Diagnostic.Scalar.viaSystem_overlap,
  SHIGURE.Diagnostic.Scalar.map_comparison,
  SHIGURE.Diagnostic.Scalar.glue_comparison,
  SHIGURE.Diagnostic.Scalar.viaChartComplex,
  SHIGURE.Diagnostic.Scalar.viaComplex,
  SHIGURE.Diagnostic.Scalar.globalComplex,
  SHIGURE.Diagnostic.Scalar.globalComplex_eq,
  SHIGURE.Diagnostic.Scalar.chartComplex_comp,
  SHIGURE.Diagnostic.Scalar.viaComplex_overlap,
  SHIGURE.Diagnostic.Scalar.compatible,
  SHIGURE.Diagnostic.Scalar.viaSystem_compare,
  SHIGURE.Diagnostic.Scalar.viaComplex_compare,
  SHIGURE.Diagnostic.Scalar.overlapMap_comp,
  SHIGURE.Diagnostic.Scalar.overlapMap_comp_apply,
  SHIGURE.Diagnostic.Scalar.overlapSystem_comp,
  SHIGURE.Diagnostic.Scalar.overlapComplex_comp,
  SHIGURE.Diagnostic.Scalar.compareSystems_reindex,
  SHIGURE.Diagnostic.Scalar.compareSystems_restrict,
  SHIGURE.Diagnostic.Scalar.compareComplexes_reindex,
  SHIGURE.Diagnostic.Scalar.compareComplexes_restrict
]

end SHIGURE.AxiomAudit.Part5RootChart

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5RootChart
