import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Spectral.SpectrumChange
import Formal.SHIGURE.Part5.Spectral.SpectrumChartPoint
import Formal.SHIGURE.Part5.Spectral.SpectrumComplex
import Formal.SHIGURE.Part5.Spectral.SpectrumGeneral
import Formal.SHIGURE.Part5.Spectral.SpectrumPointChange
import Formal.SHIGURE.Part5.Spectral.SpectrumProduct
import Formal.SHIGURE.Part5.Spectral.SpectrumScalar
import Formal.SHIGURE.Part5.Spectral.SpectrumStalk
import Formal.SHIGURE.Part5.Spectral.SpectrumTest
import Formal.SHIGURE.Part5.Spectral.SpectrumTransfer
import Formal.SHIGURE.Part5.Spectral.SpectrumValues
import Formal.SHIGURE.Part5.Spectral.SpectrumIndicator
import Formal.SHIGURE.Part5.Spectral.SpectrumLift
import Formal.SHIGURE.Part5.Spectral.SpectrumRead
import Formal.SHIGURE.Part5.Spectral.SpectrumRefinement
import Formal.SHIGURE.Part5.Spectral.SpectrumStrict

/-! # 構成D.7・定理D.8 のスペクトル根診断の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Spectrum

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Spectral.eigenvalues_map,
  SHIGURE.Diagnostic.Spectral.pullback_square,
  SHIGURE.Diagnostic.Spectral.changeIso_zero,
  SHIGURE.Diagnostic.Spectral.changeIso_one,
  SHIGURE.Diagnostic.Spectral.changeIso_two,
  SHIGURE.Diagnostic.RootFamily.spec_comp_transition,
  SHIGURE.Diagnostic.RootFamily.rootStalk_transition,
  SHIGURE.Diagnostic.Spectral.complex,
  SHIGURE.Diagnostic.Spectral.d_squared,
  SHIGURE.Diagnostic.Spectral.changeIso,
  SHIGURE.Diagnostic.Spectral.globalStalk,
  SHIGURE.Diagnostic.Spectral.globalStalk_restrict,
  SHIGURE.Diagnostic.Spectral.empty_scheme_one,
  SHIGURE.Diagnostic.Spectral.isZero_stalk_one,
  SHIGURE.Diagnostic.Spectral.rootStalk_eigenvalues_map,
  SHIGURE.Diagnostic.Spectral.eigenStalkIso_change,
  SHIGURE.Diagnostic.Spectral.polynomial,
  SHIGURE.Diagnostic.Spectral.polynomial_monic,
  SHIGURE.Diagnostic.Spectral.polynomial_empty,
  SHIGURE.Diagnostic.Spectral.polynomial_dvd,
  SHIGURE.Diagnostic.Spectral.polynomial_map,
  SHIGURE.Diagnostic.Spectral.projection,
  SHIGURE.Diagnostic.Spectral.finite_projection,
  SHIGURE.Diagnostic.Spectral.closed_embed,
  SHIGURE.Diagnostic.Spectral.scalarFactor,
  SHIGURE.Diagnostic.Spectral.scalarFactor_eq_linear,
  SHIGURE.Diagnostic.Spectral.scalar_product_map,
  SHIGURE.Diagnostic.Spectral.eval_map_scalar_product,
  SHIGURE.Diagnostic.Spectral.values_scalar_product,
  SHIGURE.Diagnostic.Spectral.complex_scalarFactor_eq_scalarComplex,
  SHIGURE.Diagnostic.Spectral.eigenStalkIso,
  SHIGURE.Diagnostic.Spectral.eigenStalkIso_apply,
  SHIGURE.Diagnostic.Spectral.stalkIso,
  SHIGURE.Diagnostic.Spectral.stalkIso_zero,
  SHIGURE.Diagnostic.Spectral.stalkIso_one,
  SHIGURE.Diagnostic.Spectral.stalkIso_two,
  SHIGURE.Diagnostic.Spectral.dualProduct,
  SHIGURE.Diagnostic.Spectral.dual_values_test,
  SHIGURE.Diagnostic.RootFamily.transfer,
  SHIGURE.Diagnostic.RootFamily.transfer_apply,
  SHIGURE.Diagnostic.RootFamily.transfer_values,
  SHIGURE.Diagnostic.Spectral.eigenvalues,
  SHIGURE.Diagnostic.Spectral.mem_eigenvalues,
  SHIGURE.Diagnostic.Spectral.eigenvalues_mono,
  SHIGURE.Diagnostic.Spectral.eigenvalueSystem,
  SHIGURE.Diagnostic.Spectral.eigenvalueSystem_obj,
  SHIGURE.Diagnostic.Spectral.eigenvalueSystem_map_apply,
  SHIGURE.Diagnostic.Spectral.values_polynomial,
  SHIGURE.Diagnostic.Spectral.valueSystemIso,
  SHIGURE.Diagnostic.Spectral.valueSystemIso_hom_app_apply,
  SHIGURE.Diagnostic.Spectral.valueSystemIso_inv_app_apply,
  SHIGURE.Diagnostic.Spectral.exists_strict_indicator,
  SHIGURE.Diagnostic.Spectral.finite_global_values,
  SHIGURE.Diagnostic.Spectral.globalStalk_symm_sum,
  SHIGURE.SmallEtale.strictImage,
  SHIGURE.SmallEtale.strictImage_apply,
  SHIGURE.SmallEtale.strictImage_unique,
  SHIGURE.Diagnostic.Spectral.globalStalk_indicator,
  SHIGURE.SmallEtale.parameter_chart,
  SHIGURE.SmallEtale.res_whole,
  SHIGURE.SmallEtale.parameterGerm,
  SHIGURE.SmallEtale.parameterGerm_apply,
  SHIGURE.SmallEtale.strict_chart
]

end SHIGURE.AxiomAudit.Part5Spectrum

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Spectrum
