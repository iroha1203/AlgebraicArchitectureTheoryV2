import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Spectral.TestAction
import Formal.SHIGURE.Part5.Spectral.TestAtlas
import Formal.SHIGURE.Part5.Spectral.TestDescent
import Formal.SHIGURE.Part5.Spectral.TestFrames
import Formal.SHIGURE.Part5.Spectral.TestProduct
import Formal.SHIGURE.Part5.Spectral.TestRealization
import Formal.SHIGURE.Part5.Spectral.TestRecover

/-! # 定理D.8・16.32 の原始式の降下とアトラスでの復元の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5TestDescent

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Tests.product_regular,
  SHIGURE.Diagnostic.Tests.polynomial_basedPoint,
  SHIGURE.Diagnostic.Tests.polynomial_frameCoefficient,
  SHIGURE.Diagnostic.Tests.polynomial_basedPoint_charpoly,
  SHIGURE.Diagnostic.Tests.polynomial_action_points,
  SHIGURE.Diagnostic.Tests.polynomial_action,
  SHIGURE.Diagnostic.Tests.polynomial_regularOrbit,
  SHIGURE.Diagnostic.Tests.atlas,
  SHIGURE.Diagnostic.Tests.product_atlas,
  SHIGURE.Diagnostic.Tests.atlasIso,
  SHIGURE.Diagnostic.Tests.coefficients,
  SHIGURE.Diagnostic.Tests.descended,
  SHIGURE.Diagnostic.Tests.descendedIso,
  SHIGURE.Diagnostic.Tests.descendedIso_compare,
  SHIGURE.Diagnostic.Tests.frames_test,
  SHIGURE.Diagnostic.Tests.realize,
  SHIGURE.Diagnostic.Tests.data,
  SHIGURE.Diagnostic.Tests.dataIso,
  SHIGURE.Diagnostic.Tests.product,
  SHIGURE.Diagnostic.Tests.product_map,
  SHIGURE.Diagnostic.Tests.product_monic,
  SHIGURE.Diagnostic.Tests.product_dvd,
  SHIGURE.Diagnostic.Tests.unpack,
  SHIGURE.Diagnostic.Tests.factor_eq,
  SHIGURE.Diagnostic.Tests.factor_pullback,
  SHIGURE.Diagnostic.Tests.framed,
  SHIGURE.Diagnostic.Tests.recoverIso,
  SHIGURE.Diagnostic.Tests.polynomial_of_iso,
  SHIGURE.Diagnostic.Tests.product_of_iso,
  SHIGURE.Diagnostic.Tests.product_framed
]

end SHIGURE.AxiomAudit.Part5TestDescent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5TestDescent
