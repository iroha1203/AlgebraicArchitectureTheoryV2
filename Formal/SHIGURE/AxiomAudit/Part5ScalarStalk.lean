import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.CellGenerated
import Formal.SHIGURE.Part5.Geometry.RootGenerated
import Formal.SHIGURE.Part5.Geometry.RootStalkComplex
import Formal.SHIGURE.Part5.Geometry.RootValueSystem
import Formal.SHIGURE.Part5.Geometry.ScalarDifferential
import Formal.SHIGURE.Part5.Geometry.ScalarDimension
import Formal.SHIGURE.Part5.Geometry.ScalarExtend
import Formal.SHIGURE.Part5.Geometry.ScalarFlat
import Formal.SHIGURE.Part5.Geometry.ScalarInput
import Formal.SHIGURE.Part5.Geometry.ScalarPartition
import Formal.SHIGURE.Part5.Geometry.ScalarReindex
import Formal.SHIGURE.Part5.Geometry.ScalarStalk
import Formal.SHIGURE.Part5.Geometry.ScalarStratum
import Formal.SHIGURE.Part5.Geometry.ScalarTerm
import Formal.SHIGURE.Part5.Geometry.ScalarTest
import Formal.SHIGURE.Part5.Geometry.ScalarUniversal

/-! # 定理16.9 の診断複体の茎と係数変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ScalarStalk

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.CellSheaf.generated,
  SHIGURE.Diagnostic.CellSheaf.generated_zero_proj,
  SHIGURE.Diagnostic.CellSheaf.generated_one_proj_some,
  SHIGURE.Diagnostic.CellSheaf.generated_one_proj_none,
  SHIGURE.Diagnostic.CellSheaf.generated_two_proj_some,
  SHIGURE.Diagnostic.CellSheaf.generated_two_proj_none,
  SHIGURE.Diagnostic.CellSheaf.complexIso_hom_generated,
  SHIGURE.Diagnostic.RootFamily.changeScalarIso,
  SHIGURE.Diagnostic.RootFamily.changeScalarIso_generated,
  SHIGURE.Diagnostic.RootFamily.stalkComplexIso,
  SHIGURE.Diagnostic.RootFamily.stalkComplexIso_zero,
  SHIGURE.Diagnostic.RootFamily.stalkComplexIso_one,
  SHIGURE.Diagnostic.RootFamily.stalkComplexIso_two,
  SHIGURE.Diagnostic.RootFamily.valueSystem,
  SHIGURE.Diagnostic.RootFamily.valueSystem_obj,
  SHIGURE.Diagnostic.RootFamily.valueSystem_map,
  SHIGURE.Diagnostic.RootFamily.valueSystem_map_apply,
  SHIGURE.Diagnostic.RootFamily.stalkValueIso,
  SHIGURE.Diagnostic.RootFamily.rootStalk_restrict,
  SHIGURE.Diagnostic.RootFamily.stalkValueIso_restrict,
  SHIGURE.Diagnostic.RootFamily.stalkSystemIso,
  SHIGURE.Diagnostic.RootFamily.stalkSystemIso_hom_app_apply,
  SHIGURE.Diagnostic.RootFamily.stalkSystemIso_inv_app_apply,
  SHIGURE.Diagnostic.Scalar.termEquiv_d₀,
  SHIGURE.Diagnostic.Scalar.termEquiv_d₁,
  SHIGURE.Diagnostic.Scalar.complexIso,
  SHIGURE.Diagnostic.Scalar.complexIso_hom_f_zero,
  SHIGURE.Diagnostic.Scalar.complexIso_hom_f_one,
  SHIGURE.Diagnostic.Scalar.complexIso_hom_f_two,
  SHIGURE.Diagnostic.Scalar.complexIso_inv_f_zero,
  SHIGURE.Diagnostic.Scalar.complexIso_inv_f_one,
  SHIGURE.Diagnostic.Scalar.complexIso_inv_f_two,
  SHIGURE.Diagnostic.RootFamily.scalarFiber,
  SHIGURE.Diagnostic.RootFamily.scalarFiberIso,
  SHIGURE.Diagnostic.RootFamily.finiteDimensional_scalarFiber_homology,
  SHIGURE.Diagnostic.RootFamily.scalarFiberIsoOfPartition,
  SHIGURE.Diagnostic.RootFamily.atPoint_eq_iff_of_stratum,
  SHIGURE.Diagnostic.RootFamily.scalarFiberIsoOfStratum,
  SHIGURE.Diagnostic.RootFamily.finrank_scalarFiber_eq_of_stratum,
  SHIGURE.Diagnostic.RootFamily.scalarFiberIsoOnStratum,
  SHIGURE.Diagnostic.RootFamily.finrank_scalarFiber_eq_on_stratum,
  SHIGURE.Diagnostic.Input.extendScalarsIso,
  SHIGURE.Diagnostic.Input.extendScalarsIso_zero,
  SHIGURE.Diagnostic.Input.extendScalarsIso_one,
  SHIGURE.Diagnostic.Input.extendScalarsIso_two,
  SHIGURE.Diagnostic.Input.flatCoefficientsIso,
  SHIGURE.Diagnostic.Input.flatCoefficientsIso_hom,
  SHIGURE.Diagnostic.Input.flatCoefficientsIso_inv,
  SHIGURE.Diagnostic.Input.extendScalars_additive,
  SHIGURE.Diagnostic.Input.extendScalars_preservesHomology,
  SHIGURE.Diagnostic.Input.flatHomologyIso,
  SHIGURE.Diagnostic.Input.flatHomologyEquiv,
  SHIGURE.Diagnostic.Input.flatHomologyIso_naturality,
  SHIGURE.Diagnostic.Scalar.data,
  SHIGURE.Diagnostic.Scalar.data_value,
  SHIGURE.Diagnostic.Scalar.input,
  SHIGURE.Diagnostic.Scalar.seen_iff,
  SHIGURE.Diagnostic.Family.reindexIso,
  SHIGURE.Diagnostic.Family.reindexIso_hom,
  SHIGURE.Diagnostic.Scalar.labelEquiv,
  SHIGURE.Diagnostic.Scalar.labelEquiv_apply,
  SHIGURE.Diagnostic.Scalar.visible_labelEquiv,
  SHIGURE.Diagnostic.Scalar.partitionIso,
  SHIGURE.Diagnostic.Scalar.partitionIso_inv,
  SHIGURE.Diagnostic.Scalar.finrank_eq_of_partition,
  SHIGURE.Diagnostic.Scalar.evalAt,
  SHIGURE.Diagnostic.Scalar.evalAt_down,
  SHIGURE.Diagnostic.Scalar.LabelIndex,
  SHIGURE.Diagnostic.Scalar.RootIndex,
  SHIGURE.Diagnostic.Scalar.mem_root_iff,
  SHIGURE.Diagnostic.Scalar.mem_root_iff_visible,
  SHIGURE.Diagnostic.Scalar.reindex,
  SHIGURE.Diagnostic.Scalar.reindex_apply_snd_coe,
  SHIGURE.Diagnostic.Scalar.reindex_apply_fst_fst,
  SHIGURE.Diagnostic.Scalar.reindex_apply_fst_snd_coe,
  SHIGURE.Diagnostic.Scalar.reindex_symm_apply_fst_fst,
  SHIGURE.Diagnostic.Scalar.reindex_symm_apply_fst_snd,
  SHIGURE.Diagnostic.Scalar.reindex_symm_apply_snd_coe,
  SHIGURE.Diagnostic.RootFamily.scalarStalkIso,
  SHIGURE.Diagnostic.RootFamily.scalarStalk,
  SHIGURE.Diagnostic.RootFamily.scalarStalkIso_hom,
  SHIGURE.Diagnostic.Scalar.stratumIdeal,
  SHIGURE.Diagnostic.Scalar.stratumIdeal_le_ker_iff,
  SHIGURE.Diagnostic.Scalar.stratumDenom,
  SHIGURE.Diagnostic.Scalar.isUnit_stratumDenom_iff,
  SHIGURE.Diagnostic.Scalar.StratumRing,
  SHIGURE.Diagnostic.Scalar.stratumMap,
  SHIGURE.Diagnostic.Scalar.stratumInclusion,
  SHIGURE.Diagnostic.Scalar.isImmersion_stratumInclusion,
  SHIGURE.Diagnostic.Scalar.stratumMap_eq,
  SHIGURE.Diagnostic.Scalar.isUnit_stratumMap_sub,
  SHIGURE.Diagnostic.Scalar.exists_stratum_lift,
  SHIGURE.Diagnostic.Scalar.stratum_eq_iff,
  SHIGURE.Diagnostic.Scalar.exists_stratum_lift_iff,
  SHIGURE.Diagnostic.Scalar.existsUnique_stratumInclusion_iff,
  SHIGURE.Diagnostic.Scalar.valuesFun,
  SHIGURE.Diagnostic.Scalar.VisibleIndex,
  SHIGURE.Diagnostic.Scalar.termEquiv,
  SHIGURE.Diagnostic.Scalar.termEquiv_apply,
  SHIGURE.Diagnostic.Scalar.proj_termEquiv_symm_apply,
  SHIGURE.Diagnostic.Scalar.pair_label,
  SHIGURE.Diagnostic.Scalar.pair_seen,
  SHIGURE.Diagnostic.Scalar.readingMap,
  SHIGURE.Diagnostic.Scalar.readingMap_affineSpace,
  SHIGURE.Diagnostic.Scalar.universal_product_map,
  SHIGURE.Diagnostic.Scalar.universalComplexIso,
  SHIGURE.Diagnostic.Scalar.universalComplexIso_zero,
  SHIGURE.Diagnostic.Scalar.universalComplexIso_one,
  SHIGURE.Diagnostic.Scalar.universalComplexIso_two
]

end SHIGURE.AxiomAudit.Part5ScalarStalk

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ScalarStalk
