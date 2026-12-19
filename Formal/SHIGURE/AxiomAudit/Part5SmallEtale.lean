import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.EtaleAffine
import Formal.SHIGURE.Part5.Geometry.EtaleChangePoint
import Formal.SHIGURE.Part5.Geometry.EtaleConstant
import Formal.SHIGURE.Part5.Geometry.EtaleContinuous
import Formal.SHIGURE.Part5.Geometry.EtaleCover
import Formal.SHIGURE.Part5.Geometry.EtaleEvaluate
import Formal.SHIGURE.Part5.Geometry.EtaleGerm
import Formal.SHIGURE.Part5.Geometry.EtaleHenselian
import Formal.SHIGURE.Part5.Geometry.EtaleIdempotent
import Formal.SHIGURE.Part5.Geometry.EtaleInverse
import Formal.SHIGURE.Part5.Geometry.EtaleKan
import Formal.SHIGURE.Part5.Geometry.EtaleLocal
import Formal.SHIGURE.Part5.Geometry.EtaleLocalRing
import Formal.SHIGURE.Part5.Geometry.EtaleLocally
import Formal.SHIGURE.Part5.Geometry.EtalePoint
import Formal.SHIGURE.Part5.Geometry.EtalePointTest
import Formal.SHIGURE.Part5.Geometry.EtalePolynomial
import Formal.SHIGURE.Part5.Geometry.EtaleRefine
import Formal.SHIGURE.Part5.Geometry.EtaleSimpleRoot
import Formal.SHIGURE.Part5.Geometry.EtaleStrict
import Formal.SHIGURE.Part5.Geometry.EtaleUnits
import Formal.SHIGURE.Part5.Geometry.EtaleAffineTest
import Formal.SHIGURE.Part5.Geometry.EtaleSplitSet

/-! # 補題D.1 の小エタールサイトと厳密局所環の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5SmallEtale

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SmallEtale.exists_affine,
  SHIGURE.SmallEtale.affineNeighborhood,
  SHIGURE.SmallEtale.exists_affine_refinement,
  SHIGURE.SmallEtale.affineNeighborhood_cofiltered,
  SHIGURE.SmallEtale.affineNeighborhood_initial,
  SHIGURE.SmallEtale.affineIsColimit,
  SHIGURE.SmallEtale.exists_affine_section,
  SHIGURE.SmallEtale.arrow_injective,
  SHIGURE.SmallEtale.changeLifts,
  SHIGURE.SmallEtale.arrow_changeLifts_hom,
  SHIGURE.SmallEtale.arrow_changeLifts_inv,
  SHIGURE.SmallEtale.mapPresheafFiber,
  SHIGURE.SmallEtale.toPresheafFiber_mapPresheafFiber,
  SHIGURE.SmallEtale.changePresheafFiber,
  SHIGURE.SmallEtale.germ_changePresheafFiber,
  SHIGURE.SmallEtale.constToLocallyConstant,
  SHIGURE.SmallEtale.constToLocallyConstant_isLocallyInjective,
  SHIGURE.SmallEtale.constToLocallyConstant_isLocallySurjective,
  SHIGURE.SmallEtale.constantSheafIso,
  SHIGURE.SmallEtale.constantSheafIso_fac,
  SHIGURE.SmallEtale.constToLocallyConstantModule,
  SHIGURE.SmallEtale.constToLocallyConstantModule_isLocallyInjective,
  SHIGURE.SmallEtale.constToLocallyConstantModule_isLocallySurjective,
  SHIGURE.SmallEtale.hasSheafifyModule,
  SHIGURE.SmallEtale.moduleWEqualsLocallyBijective,
  SHIGURE.SmallEtale.constantModuleSheafIso,
  SHIGURE.SmallEtale.constantModuleSheafIso_fac,
  SHIGURE.SmallEtale.change,
  SHIGURE.SmallEtale.changeFst,
  SHIGURE.SmallEtale.change_isPullback,
  SHIGURE.SmallEtale.change_map_isPullback,
  SHIGURE.SmallEtale.change_coverPreserving,
  SHIGURE.SmallEtale.change_isContinuous,
  SHIGURE.SmallEtale.etale_left,
  SHIGURE.SmallEtale.exists_geometricPoint,
  SHIGURE.SmallEtale.mem_smallEtaleTopology_of_surjective,
  SHIGURE.SmallEtale.mem_smallEtaleTopology_iff,
  SHIGURE.SmallEtale.exists_refinement_of_germ_eq,
  SHIGURE.SmallEtale.isLocallyInjective_of_stalk,
  SHIGURE.SmallEtale.isLocallySurjective_of_stalk,
  SHIGURE.SmallEtale.isIso_iff_sheafFiber,
  SHIGURE.SmallEtale.forget_preservesFilteredColimits,
  SHIGURE.SmallEtale.isIso_iff_stalk,
  SHIGURE.SmallEtale.sectionGerm_res,
  SHIGURE.SmallEtale.toField,
  SHIGURE.SmallEtale.toField_sectionGerm,
  SHIGURE.SmallEtale.overBase,
  SHIGURE.SmallEtale.liftTo,
  SHIGURE.SmallEtale.arrow,
  SHIGURE.SmallEtale.arrow_comp,
  SHIGURE.SmallEtale.arrow_map,
  SHIGURE.SmallEtale.arrow_liftTo,
  SHIGURE.SmallEtale.stalk,
  SHIGURE.SmallEtale.germ,
  SHIGURE.SmallEtale.germ_eq,
  SHIGURE.SmallEtale.map_germ,
  SHIGURE.SmallEtale.henselian_strictRing,
  SHIGURE.SmallEtale.toField_map_dvd,
  SHIGURE.SmallEtale.existsUnique_root_lift,
  SHIGURE.SmallEtale.sheafPullback_unit_val,
  SHIGURE.SmallEtale.mapPresheafFiber_postcomp,
  SHIGURE.SmallEtale.sheafPullbackFiberMap,
  SHIGURE.SmallEtale.isIso_sheafPullback_unit,
  SHIGURE.SmallEtale.isIso_change_unit,
  SHIGURE.SmallEtale.inverseFiberIso,
  SHIGURE.SmallEtale.inverseFiberIso_hom_app,
  SHIGURE.SmallEtale.inverseFiberIso_hom_app_comp,
  SHIGURE.SmallEtale.toPresheafFiber_inverseFiberIso_hom,
  SHIGURE.SmallEtale.presheafFiberHomEquiv,
  SHIGURE.SmallEtale.presheafFiberHomEquiv_app_π,
  SHIGURE.SmallEtale.isIso_mapPresheafFiber_of_isLeftKanExtension,
  SHIGURE.SmallEtale.isIso_changePresheafFiber_lanUnit,
  SHIGURE.SmallEtale.unit_iff,
  SHIGURE.SmallEtale.local_strictRing,
  SHIGURE.SmallEtale.ker_toField,
  SHIGURE.SmallEtale.functions,
  SHIGURE.SmallEtale.res,
  SHIGURE.SmallEtale.evaluate,
  SHIGURE.SmallEtale.evaluate_res,
  SHIGURE.SmallEtale.rings,
  SHIGURE.SmallEtale.strictRing,
  SHIGURE.SmallEtale.sectionGerm,
  SHIGURE.SmallEtale.exists_section,
  SHIGURE.SmallEtale.locallyConstantPresheaf,
  SHIGURE.SmallEtale.locallyConstantPresheaf_map_apply,
  SHIGURE.SmallEtale.locallyConstantPresheaf_isSheaf,
  SHIGURE.SmallEtale.locallyConstantSheaf,
  SHIGURE.SmallEtale.locallyConstantModulePresheaf,
  SHIGURE.SmallEtale.locallyConstantModulePresheaf_forget,
  SHIGURE.SmallEtale.locallyConstantModulePresheaf_isSheaf,
  SHIGURE.SmallEtale.locallyConstantModuleSheaf,
  SHIGURE.SmallEtale.lifts,
  SHIGURE.SmallEtale.cofiltered,
  SHIGURE.SmallEtale.point,
  SHIGURE.SmallEtale.whole,
  SHIGURE.SmallEtale.wholeLift,
  SHIGURE.SmallEtale.arrow_whole,
  SHIGURE.SmallEtale.germ_whole_zero,
  SHIGURE.SmallEtale.no_lift_empty,
  SHIGURE.SmallEtale.exists_sections,
  SHIGURE.SmallEtale.exists_monic,
  SHIGURE.SmallEtale.exists_monic_residue,
  SHIGURE.SmallEtale.exists_refinement,
  SHIGURE.SmallEtale.isSepClosed_residueField_of_simpleRoot,
  SHIGURE.SmallEtale.lift_simple,
  SHIGURE.SmallEtale.strict_simple,
  SHIGURE.SmallEtale.residue_isSepClosed,
  SHIGURE.SmallEtale.exists_unit,
  SHIGURE.SmallEtale.not_affineNeighborhood_whole_sigma,
  SHIGURE.SmallEtale.affineNeighborhood_sigma_component,
  SHIGURE.SmallEtale.locallyConstantPresheaf_eq_splitSetPresheaf
]

end SHIGURE.AxiomAudit.Part5SmallEtale

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5SmallEtale
