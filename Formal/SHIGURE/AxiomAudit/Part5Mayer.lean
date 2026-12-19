import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.MayerArea
import Formal.SHIGURE.Part5.Diagnostics.MayerBiprod
import Formal.SHIGURE.Part5.Diagnostics.MayerCone
import Formal.SHIGURE.Part5.Diagnostics.MayerDelta
import Formal.SHIGURE.Part5.Diagnostics.MayerExact
import Formal.SHIGURE.Part5.Diagnostics.MayerLaw
import Formal.SHIGURE.Part5.Diagnostics.MayerLong
import Formal.SHIGURE.Part5.Diagnostics.MayerMaps
import Formal.SHIGURE.Part5.Diagnostics.MayerRegions
import Formal.SHIGURE.Part5.Diagnostics.MayerRow
import Formal.SHIGURE.Part5.Diagnostics.MayerShort
import Formal.SHIGURE.Part5.Diagnostics.MayerStandard
import Formal.SHIGURE.Part5.Diagnostics.MayerSum
import Formal.SHIGURE.Part5.Diagnostics.MayerTest

/-! # 定理16.24 の長完全列と四領域の比較錐の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Mayer

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Gluing.Area.exact_sequence,
  SHIGURE.Diagnostic.Gluing.Area.localMap,
  SHIGURE.Diagnostic.Gluing.Area.toLocal_natural,
  SHIGURE.Diagnostic.Gluing.Area.toMeet_natural,
  SHIGURE.Diagnostic.Gluing.Area.delta_natural,
  SHIGURE.Diagnostic.Gluing.coneSum,
  SHIGURE.Diagnostic.Gluing.coneSum_hom_fst,
  SHIGURE.Diagnostic.Gluing.coneSum_hom_snd,
  SHIGURE.Diagnostic.Gluing.inl_coneSum_inv,
  SHIGURE.Diagnostic.Gluing.inr_coneSum_inv,
  SHIGURE.Diagnostic.Gluing.coneMap,
  SHIGURE.Diagnostic.Gluing.coneMap_apply,
  SHIGURE.Diagnostic.Gluing.coneMap_eq_mappingCone_map,
  SHIGURE.Diagnostic.Gluing.connecting,
  SHIGURE.Diagnostic.Gluing.connecting_eq,
  SHIGURE.Diagnostic.Gluing.connecting_natural,
  SHIGURE.Diagnostic.Gluing.long_exact_iso,
  SHIGURE.Diagnostic.Gluing.law_connecting,
  SHIGURE.Diagnostic.Gluing.law_cone_short,
  SHIGURE.Diagnostic.Gluing.law_component_short,
  SHIGURE.Diagnostic.Gluing.long_exact,
  SHIGURE.Diagnostic.Gluing.long_natural,
  SHIGURE.Diagnostic.Gluing.cone_long_exact,
  SHIGURE.Diagnostic.Gluing.Area.localIso,
  SHIGURE.Diagnostic.Gluing.Area.toLocal,
  SHIGURE.Diagnostic.Gluing.Area.toMeet,
  SHIGURE.Diagnostic.Gluing.Area.delta,
  SHIGURE.Diagnostic.Gluing.Area.toLocal_eq,
  SHIGURE.Diagnostic.Gluing.Area.toLocal_eq_homologyMap_comp,
  SHIGURE.Diagnostic.Gluing.Area.toMeet_eq_comp_homologyMap,
  SHIGURE.Diagnostic.Gluing.Area.toMeet_eq,
  SHIGURE.Diagnostic.Gluing.Area.regionIso,
  SHIGURE.Diagnostic.Gluing.Area.regions,
  SHIGURE.Diagnostic.Gluing.Area.regions_f,
  SHIGURE.Diagnostic.Gluing.Area.regions_g,
  SHIGURE.Diagnostic.Gluing.Area.regions_short,
  SHIGURE.Diagnostic.Gluing.Area.regions_long,
  SHIGURE.Diagnostic.Gluing.coneRow,
  SHIGURE.Diagnostic.Gluing.coneRow_f,
  SHIGURE.Diagnostic.Gluing.coneRow_g,
  SHIGURE.Diagnostic.Gluing.coneRow_short,
  SHIGURE.Diagnostic.Gluing.homologySum,
  SHIGURE.Diagnostic.Gluing.homologySum_hom_fst,
  SHIGURE.Diagnostic.Gluing.homologySum_hom_snd,
  SHIGURE.Diagnostic.Gluing.inl_homologySum_inv,
  SHIGURE.Diagnostic.Gluing.inr_homologySum_inv,
  SHIGURE.Diagnostic.Gluing.homologySum_natural,
  SHIGURE.Diagnostic.Gluing.erased,
  SHIGURE.Diagnostic.Gluing.erased_nonidentity,
  SHIGURE.Diagnostic.Gluing.erased_connecting,
  SHIGURE.Diagnostic.Gluing.erased_cone
]

end SHIGURE.AxiomAudit.Part5Mayer

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Mayer
