import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Spectral.TestAtlasFiber
import Formal.SHIGURE.Part5.Spectral.TestCompatible
import Formal.SHIGURE.Part5.Spectral.TestContinuous
import Formal.SHIGURE.Part5.Spectral.TestCoverage
import Formal.SHIGURE.Part5.Spectral.TestExample
import Formal.SHIGURE.Part5.Spectral.TestFamilies
import Formal.SHIGURE.Part5.Spectral.TestLocal
import Formal.SHIGURE.Part5.Spectral.TestOrbit
import Formal.SHIGURE.Part5.Spectral.TestPoint
import Formal.SHIGURE.Part5.Spectral.TestPreserves
import Formal.SHIGURE.Part5.Spectral.TestRestriction
import Formal.SHIGURE.Part5.Spectral.TestSheaf
import Formal.SHIGURE.Part5.Spectral.TestSmooth
import Formal.SHIGURE.Part5.Spectral.TestTransfer

/-! # 定理D.8・16.32 の滑らかな試験と étale 被覆の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5TestSite

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Tests.atlasTestPoint,
  SHIGURE.Diagnostic.Tests.atlasTestPoint_left,
  SHIGURE.Diagnostic.Tests.atlasTestPoint_right,
  SHIGURE.Diagnostic.Tests.atlasTestRepresentation,
  SHIGURE.Diagnostic.Tests.atlasTestRepresentation_total,
  SHIGURE.Diagnostic.Tests.atlasTestRepresentation_projection,
  SHIGURE.Diagnostic.Tests.atlasTestRepresentation_right,
  SHIGURE.Diagnostic.Tests.smooth_iff_atlas_projection,
  SHIGURE.Diagnostic.Tests.smooth_iff_atlas,
  SHIGURE.Diagnostic.Tests.localSite_compatiblePreserving,
  SHIGURE.Diagnostic.Tests.localSite_continuous,
  SHIGURE.Diagnostic.Tests.evaluation,
  SHIGURE.Diagnostic.Tests.evaluation_additive,
  SHIGURE.Diagnostic.Tests.family,
  SHIGURE.Diagnostic.Tests.coverage,
  SHIGURE.Diagnostic.Tests.topology,
  SHIGURE.Diagnostic.Tests.family_mem,
  SHIGURE.Diagnostic.Tests.identityTest,
  SHIGURE.Diagnostic.Tests.whole_family,
  SHIGURE.Diagnostic.Tests.empty_not_cover,
  SHIGURE.Diagnostic.Tests.coverage_test,
  SHIGURE.Diagnostic.Tests.exists_vertical_iso,
  SHIGURE.Diagnostic.Tests.mem_iff_arrow_mem,
  SHIGURE.Diagnostic.Tests.ofArrows_eq_ofArrows_arrow,
  SHIGURE.Diagnostic.Tests.ofArrows_mem_topology,
  SHIGURE.Diagnostic.Tests.arrow_ext,
  SHIGURE.Diagnostic.Tests.along,
  SHIGURE.Diagnostic.Tests.along_base,
  SHIGURE.Diagnostic.Tests.along_arrow,
  SHIGURE.Diagnostic.Tests.localSite,
  SHIGURE.Diagnostic.Tests.localSite_map,
  SHIGURE.Diagnostic.Tests.smooth_regularOrbitMap,
  SHIGURE.Diagnostic.Tests.smooth_atlas,
  SHIGURE.Diagnostic.Tests.smooth_basedAtlas,
  SHIGURE.Diagnostic.Tests.pointTest,
  SHIGURE.Diagnostic.Tests.pointTest_iff,
  SHIGURE.Diagnostic.Tests.smooth_identity,
  SHIGURE.Diagnostic.Tests.not_smooth_point,
  SHIGURE.Diagnostic.Tests.point_test,
  SHIGURE.Diagnostic.Tests.exists_factor_localSite_map,
  SHIGURE.Diagnostic.Tests.localSite_coverPreserving,
  SHIGURE.Diagnostic.Tests.restrict,
  SHIGURE.Diagnostic.Tests.arrow,
  SHIGURE.Diagnostic.Tests.arrow_base,
  SHIGURE.Diagnostic.Tests.factor,
  SHIGURE.Diagnostic.Tests.factor_base,
  SHIGURE.Diagnostic.Tests.factor_arrow,
  SHIGURE.Diagnostic.Tests.isIso_arrow_whole,
  SHIGURE.Diagnostic.Tests.isSheaf_of_localSite,
  SHIGURE.Diagnostic.Tests.All,
  SHIGURE.Diagnostic.Tests.object,
  SHIGURE.Diagnostic.Tests.smooth,
  SHIGURE.Diagnostic.Tests.Site,
  SHIGURE.Diagnostic.Tests.smooth_iff,
  SHIGURE.Diagnostic.Tests.smooth_restrict,
  SHIGURE.Diagnostic.Tests.smoothTopology,
  SHIGURE.Diagnostic.Tests.universalTransfer,
  SHIGURE.Diagnostic.Tests.universalTransfer_left,
  SHIGURE.Diagnostic.Tests.universalTransfer_right,
  SHIGURE.Diagnostic.Tests.universalTransfer_bijective,
  SHIGURE.Diagnostic.Tests.representFiber,
  SHIGURE.Diagnostic.Tests.representFiber_total,
  SHIGURE.Diagnostic.Tests.representFiber_projection
]

end SHIGURE.AxiomAudit.Part5TestSite

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5TestSite
