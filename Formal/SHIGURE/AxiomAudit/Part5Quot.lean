import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.QuotApplication
import Formal.SHIGURE.Part5.Diagnostics.QuotDual
import Formal.SHIGURE.Part5.Diagnostics.QuotLink
import Formal.SHIGURE.Part5.Diagnostics.QuotLong
import Formal.SHIGURE.Part5.Diagnostics.QuotLow
import Formal.SHIGURE.Part5.Diagnostics.QuotMap
import Formal.SHIGURE.Part5.Diagnostics.QuotOne
import Formal.SHIGURE.Part5.Diagnostics.QuotSequence
import Formal.SHIGURE.Part5.Diagnostics.QuotTest
import Formal.SHIGURE.Part5.Diagnostics.QuotTwo
import Formal.SHIGURE.Part5.Diagnostics.QuotZero

/-! # 定理16.6 の双対短完全列の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Quot

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Input.component_exact,
  SHIGURE.Diagnostic.Input.restrict_exact,
  SHIGURE.Diagnostic.Image.dual_zero,
  SHIGURE.Diagnostic.Image.dualShort,
  SHIGURE.Diagnostic.Image.Q,
  SHIGURE.Diagnostic.Image.Q_d_zero,
  SHIGURE.Diagnostic.Image.Q_d_one,
  SHIGURE.Diagnostic.Image.restrictDual,
  SHIGURE.Diagnostic.Image.restrictDual_apply,
  SHIGURE.Diagnostic.Image.restrictDual_surjective,
  SHIGURE.Diagnostic.Image.ρ₀,
  SHIGURE.Diagnostic.Image.ρ₁,
  SHIGURE.Diagnostic.Image.ρ₂,
  SHIGURE.Diagnostic.Image.one_image,
  SHIGURE.Diagnostic.Image.restrictH,
  SHIGURE.Diagnostic.Image.connect,
  SHIGURE.Diagnostic.Image.evalH₂,
  SHIGURE.Diagnostic.Image.range_b,
  SHIGURE.Diagnostic.Image.range_restrictH,
  SHIGURE.Diagnostic.Image.range_connect,
  SHIGURE.Diagnostic.Image.Q_homology_zero,
  SHIGURE.Diagnostic.Image.b,
  SHIGURE.Diagnostic.Image.b_injective,
  SHIGURE.Diagnostic.Image.ρ₁_d₀,
  SHIGURE.Diagnostic.Image.ρ₂_d₁,
  SHIGURE.Diagnostic.Image.shortRestriction,
  SHIGURE.Diagnostic.Image.ρ,
  SHIGURE.Diagnostic.Image.ρ_zero,
  SHIGURE.Diagnostic.Image.ρ_one,
  SHIGURE.Diagnostic.Image.ρ_two,
  SHIGURE.Diagnostic.Image.ρ_surjective,
  SHIGURE.Diagnostic.Image.ρ₁_vertical,
  SHIGURE.Diagnostic.Image.ρ₁_mixed,
  SHIGURE.Diagnostic.Image.one_ker,
  SHIGURE.Diagnostic.Image.one_preimage,
  SHIGURE.Diagnostic.Image.eps_ρ_exact,
  SHIGURE.Diagnostic.Image.eps_ρ,
  SHIGURE.Diagnostic.Image.sequence,
  SHIGURE.Diagnostic.Image.sequence_f,
  SHIGURE.Diagnostic.Image.sequence_g,
  SHIGURE.Diagnostic.Image.shortExact,
  SHIGURE.Diagnostic.Image.Point.ρ_arc,
  SHIGURE.Diagnostic.Image.Point.ρ_eq_zero,
  SHIGURE.Diagnostic.Image.Point.ρ_constant,
  SHIGURE.Diagnostic.Image.Point.ρ_onto,
  SHIGURE.Diagnostic.Image.ρ₂_vertical,
  SHIGURE.Diagnostic.Image.ρ₂_mixed,
  SHIGURE.Diagnostic.Image.ρ₂_eq_zero_iff,
  SHIGURE.Diagnostic.Image.two_preimage,
  SHIGURE.Diagnostic.Image.ρ₀_A_single,
  SHIGURE.Diagnostic.Image.ρ₀_eq_zero_iff,
  SHIGURE.Diagnostic.Image.zero_preimage
]

end SHIGURE.AxiomAudit.Part5Quot

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Quot
