import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.EtaleCompare
import Formal.SHIGURE.Part5.Geometry.EtaleDual
import Formal.SHIGURE.Part5.Geometry.EtaleFiber
import Formal.SHIGURE.Part5.Geometry.EtaleFiberTest
import Formal.SHIGURE.Part5.Geometry.EtaleInjective
import Formal.SHIGURE.Part5.Geometry.EtaleParameter
import Formal.SHIGURE.Part5.Geometry.EtaleRestrict
import Formal.SHIGURE.Part5.Geometry.EtaleRootAbove
import Formal.SHIGURE.Part5.Geometry.EtaleRootAffine
import Formal.SHIGURE.Part5.Geometry.EtaleRootChange
import Formal.SHIGURE.Part5.Geometry.EtaleRootFiber
import Formal.SHIGURE.Part5.Geometry.EtaleRootStalk
import Formal.SHIGURE.Part5.Geometry.EtaleSeparate
import Formal.SHIGURE.Part5.Geometry.EtaleSingleton
import Formal.SHIGURE.Part5.Geometry.EtaleSubfamily
import Formal.SHIGURE.Part5.Geometry.EtaleValues
import Formal.SHIGURE.Part5.Geometry.RootComposition

/-! # 補題D.1・D.6 の根スキームの茎と比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5RootStalk

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SmallEtale.compareAbove,
  SHIGURE.SmallEtale.compareAbove_fst,
  SHIGURE.SmallEtale.compareAbove_snd,
  SHIGURE.SmallEtale.compareAbove_map,
  SHIGURE.SmallEtale.compareAdj,
  SHIGURE.SmallEtale.compare,
  SHIGURE.SmallEtale.homEquiv_compare,
  SHIGURE.SmallEtale.compareFiber,
  SHIGURE.SmallEtale.compareFiber_fst,
  SHIGURE.SmallEtale.compareFiber_snd,
  SHIGURE.SmallEtale.fiberTo_compareAbove,
  SHIGURE.SmallEtale.isIso_comap_compareFiber,
  SHIGURE.SmallEtale.germ_compare,
  SHIGURE.SmallEtale.compare_readFiber,
  SHIGURE.SmallEtale.isIso_stalk_compare,
  SHIGURE.SmallEtale.isZero_splitStalk_empty,
  SHIGURE.SmallEtale.singleValueStalk,
  SHIGURE.SmallEtale.singleValueStalk_apply,
  SHIGURE.SmallEtale.splitStalk_germ_const,
  SHIGURE.SmallEtale.repeatedStalk,
  SHIGURE.SmallEtale.repeatedStalk_apply,
  SHIGURE.SmallEtale.repeatedStalk_germ_const,
  SHIGURE.SmallEtale.dual_pair_range,
  SHIGURE.SmallEtale.dualStalk,
  SHIGURE.SmallEtale.dualStalk_apply,
  SHIGURE.SmallEtale.dualStalk_germ_const,
  SHIGURE.SmallEtale.direct,
  SHIGURE.SmallEtale.directIso,
  SHIGURE.SmallEtale.above,
  SHIGURE.SmallEtale.fiberTo,
  SHIGURE.SmallEtale.fiberTo_fst,
  SHIGURE.SmallEtale.fiberTo_snd,
  SHIGURE.SmallEtale.fiberTo_map,
  SHIGURE.SmallEtale.readFiber,
  SHIGURE.SmallEtale.germ_readFiber,
  SHIGURE.SmallEtale.read_constant,
  SHIGURE.SmallEtale.read_constant_ne,
  SHIGURE.SmallEtale.read_empty,
  SHIGURE.SmallEtale.fiberTo_isPullback,
  SHIGURE.SmallEtale.readFiber_injective,
  SHIGURE.SmallEtale.exists_parameter,
  SHIGURE.SmallEtale.restrictionAbove,
  SHIGURE.SmallEtale.restrictionAbove_fst,
  SHIGURE.SmallEtale.restrictionAbove_snd,
  SHIGURE.SmallEtale.restrictionAbove_id,
  SHIGURE.SmallEtale.restrictionAbove_comp,
  SHIGURE.SmallEtale.restrictionAbove_naturality,
  SHIGURE.SmallEtale.restriction,
  SHIGURE.SmallEtale.restriction_app,
  SHIGURE.SmallEtale.restriction_id,
  SHIGURE.SmallEtale.restriction_comp,
  SHIGURE.SmallEtale.restrictionFiber,
  SHIGURE.SmallEtale.fiberTo_restrictionAbove,
  SHIGURE.SmallEtale.restriction_readFiber,
  SHIGURE.SmallEtale.aboveRoot,
  SHIGURE.SmallEtale.aboveRoot_fst,
  SHIGURE.SmallEtale.aboveRoot_snd,
  SHIGURE.SmallEtale.atPoint,
  SHIGURE.SmallEtale.spec_atPoint,
  SHIGURE.SmallEtale.affineSquare,
  SHIGURE.SmallEtale.affineStalk,
  SHIGURE.SmallEtale.affineStalk_apply,
  SHIGURE.SmallEtale.affineStalk_restrict,
  SHIGURE.SmallEtale.splitStalk,
  SHIGURE.SmallEtale.splitStalk_apply,
  SHIGURE.SmallEtale.isIso_root_compare,
  SHIGURE.SmallEtale.rootChange,
  SHIGURE.SmallEtale.rootChange_hom,
  SHIGURE.SmallEtale.compareFiber_rootFiberIso,
  SHIGURE.SmallEtale.rootStalk_change,
  SHIGURE.SmallEtale.rootMap,
  SHIGURE.SmallEtale.rootFiber_square,
  SHIGURE.SmallEtale.rootFiberIso,
  SHIGURE.SmallEtale.rootFiberIso_fst,
  SHIGURE.SmallEtale.rootFiberIso_snd,
  SHIGURE.SmallEtale.finite_rootFiber,
  SHIGURE.SmallEtale.isIso_readFiber,
  SHIGURE.SmallEtale.rootStalk,
  SHIGURE.SmallEtale.rootStalk_apply,
  SHIGURE.SmallEtale.readFiber_indicator,
  SHIGURE.SmallEtale.readFiber_surjective_of_singletons,
  SHIGURE.SmallEtale.fiberTo_aboveRoot,
  SHIGURE.SmallEtale.root_singleton,
  SHIGURE.SmallEtale.compareAbove_restrictionAbove,
  SHIGURE.SmallEtale.restriction_compareAdj,
  SHIGURE.SmallEtale.restriction_compare,
  SHIGURE.SmallEtale.restrictionPullback,
  SHIGURE.SmallEtale.restrictionPullback_fst,
  SHIGURE.SmallEtale.restrictionPullback_snd,
  SHIGURE.SmallEtale.restriction_compare_pullback,
  SHIGURE.SmallEtale.splitStalk_restrict,
  SHIGURE.SmallEtale.rootSections,
  SHIGURE.SmallEtale.rootSections_apply,
  SHIGURE.SmallEtale.restrictionFiber_rootFiberIso,
  SHIGURE.SmallEtale.rootFiberIso_inv_restrictionFiber,
  SHIGURE.SmallEtale.rootSections_restrict,
  SHIGURE.SmallEtale.rootSections_readFiber_restrict,
  SHIGURE.SmallEtale.parameterMap,
  SHIGURE.SmallEtale.parameterMap_fst,
  SHIGURE.SmallEtale.parameterMap_snd
]

end SHIGURE.AxiomAudit.Part5RootStalk

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5RootStalk
