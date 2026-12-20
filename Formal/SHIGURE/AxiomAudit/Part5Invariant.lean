import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Spectral.InvariantBased
import Formal.SHIGURE.Part5.Spectral.InvariantChart
import Formal.SHIGURE.Part5.Spectral.InvariantComplex
import Formal.SHIGURE.Part5.Spectral.InvariantLocal
import Formal.SHIGURE.Part5.Spectral.InvariantOrbit
import Formal.SHIGURE.Part5.Spectral.InvariantPaste
import Formal.SHIGURE.Part5.Spectral.InvariantProduct
import Formal.SHIGURE.Part5.Spectral.InvariantSection
import Formal.SHIGURE.Part5.Spectral.InvariantTest
import Formal.SHIGURE.Part5.Spectral.InvariantValue

/-! # 定理D.8 の不変スカラーの降下の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Invariant

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Tests.basedCoefficient,
  SHIGURE.Diagnostic.Tests.basedCoefficient_basedPoint,
  SHIGURE.Diagnostic.Tests.basedCoefficient_action,
  SHIGURE.Diagnostic.Tests.basedCoefficientAtlasIso,
  SHIGURE.Diagnostic.Tests.invariant_of_regular,
  SHIGURE.Diagnostic.Tests.invariant_iff_regular_value,
  SHIGURE.Diagnostic.Tests.scalarCoefficients,
  SHIGURE.Diagnostic.Tests.scalarDescent,
  SHIGURE.Diagnostic.Tests.scalarDescentIso,
  SHIGURE.Diagnostic.Tests.scalarIso,
  SHIGURE.Diagnostic.Tests.scalarDescentIso_compare,
  SHIGURE.Diagnostic.Tests.standardTest,
  SHIGURE.Diagnostic.Tests.scalarAtlasIso,
  SHIGURE.Diagnostic.Tests.localUnit,
  SHIGURE.Diagnostic.Tests.localUnit_hom,
  SHIGURE.Diagnostic.Tests.local_value,
  SHIGURE.Diagnostic.Tests.local_lift,
  SHIGURE.Diagnostic.Tests.regular_value,
  SHIGURE.Diagnostic.Tests.value_of_hom,
  SHIGURE.Diagnostic.Tests.value_baseChange,
  SHIGURE.Diagnostic.Tests.paste_value,
  SHIGURE.Diagnostic.Tests.readings,
  SHIGURE.Diagnostic.Tests.scalarProduct,
  SHIGURE.Diagnostic.Tests.scalarProduct_map,
  SHIGURE.Diagnostic.Tests.scalarProduct_monic,
  SHIGURE.Diagnostic.Tests.scalarProduct_dvd,
  SHIGURE.Diagnostic.Tests.scalar,
  SHIGURE.Diagnostic.Tests.scalar_spec,
  SHIGURE.Diagnostic.Tests.scalar_map,
  SHIGURE.Diagnostic.Tests.scalar_atlas,
  SHIGURE.Diagnostic.Tests.scalar_descent_iff,
  SHIGURE.Diagnostic.Tests.regular_cancel,
  SHIGURE.Diagnostic.Tests.regular_test,
  SHIGURE.Diagnostic.Tests.existsUnique_value,
  SHIGURE.Diagnostic.Tests.reading,
  SHIGURE.Diagnostic.Tests.reading_spec,
  SHIGURE.Diagnostic.Tests.reading_natural,
  SHIGURE.Diagnostic.Tests.reading_atlas
]

end SHIGURE.AxiomAudit.Part5Invariant

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Invariant
