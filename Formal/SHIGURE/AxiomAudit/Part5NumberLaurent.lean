import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Numbering.NumberDegree
import Formal.SHIGURE.Part5.Numbering.NumberEtale
import Formal.SHIGURE.Part5.Numbering.NumberLaurent
import Formal.SHIGURE.Part5.Numbering.NumberLine
import Formal.SHIGURE.Part5.Numbering.NumberRadical
import Formal.SHIGURE.Part5.Numbering.NumberSeparated
import Formal.SHIGURE.Part5.Numbering.NumberStandard
import Formal.SHIGURE.Part5.Numbering.NumberTwoValues
import Formal.SHIGURE.Part5.Numbering.NumberValuation

/-! # 例D.10 の幾何と交換モノドロミーの公理監査 -/

namespace SHIGURE.AxiomAudit.Part5NumberLaurent

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Numbering.separated_natDegree,
  SHIGURE.Diagnostic.Numbering.radical_natDegree,
  SHIGURE.Diagnostic.Numbering.separated_finite_free,
  SHIGURE.Diagnostic.Numbering.radical_finite_free,
  SHIGURE.Diagnostic.Numbering.separated_finite_surjective,
  SHIGURE.Diagnostic.Numbering.radical_finite_surjective,
  SHIGURE.Diagnostic.Numbering.aeval_derivative_separated,
  SHIGURE.Diagnostic.Numbering.isUnit_derivative_separated,
  SHIGURE.Diagnostic.Numbering.etale_separated,
  SHIGURE.Diagnostic.Numbering.aeval_derivative_radical,
  SHIGURE.Diagnostic.Numbering.radical_root_sq,
  SHIGURE.Diagnostic.Numbering.radical_root_unit,
  SHIGURE.Diagnostic.Numbering.isUnit_derivative_radical,
  SHIGURE.Diagnostic.Numbering.etale_radical,
  SHIGURE.Diagnostic.Numbering.etale_separated_parameter,
  SHIGURE.Diagnostic.Numbering.etale_radical_parameter,
  SHIGURE.Diagnostic.Numbering.laurentSquare,
  SHIGURE.Diagnostic.Numbering.laurentSquare_C,
  SHIGURE.Diagnostic.Numbering.laurentSquare_parameter,
  SHIGURE.Diagnostic.Numbering.radicalLaurentEquiv,
  SHIGURE.Diagnostic.Numbering.radicalLaurentEquiv_root,
  SHIGURE.Diagnostic.Numbering.radicalLaurentEquiv_comp_of,
  SHIGURE.Diagnostic.Numbering.radicalLaurentIso,
  SHIGURE.Diagnostic.Numbering.radicalLaurentIso_projection,
  SHIGURE.Diagnostic.Numbering.connectedSpace_radical,
  SHIGURE.Diagnostic.Numbering.puncturedLine,
  SHIGURE.Diagnostic.Numbering.isOpenImmersion_puncturedLine,
  SHIGURE.Diagnostic.Numbering.range_puncturedLine,
  SHIGURE.Diagnostic.Numbering.separated_map_toLaurent,
  SHIGURE.Diagnostic.Numbering.radical_map_toLaurent,
  SHIGURE.Diagnostic.Numbering.separated_line_isPullback,
  SHIGURE.Diagnostic.Numbering.radical_line_isPullback,
  SHIGURE.Diagnostic.Numbering.exists_origin,
  SHIGURE.Diagnostic.Numbering.map_at_origin,
  SHIGURE.Diagnostic.Numbering.values_at_origin,
  SHIGURE.Diagnostic.Numbering.card_fiber_at_origin,
  SHIGURE.Diagnostic.Numbering.card_radical_at,
  SHIGURE.Diagnostic.Numbering.nonempty_radical_order,
  SHIGURE.Diagnostic.Numbering.monodromy_radical,
  SHIGURE.Diagnostic.Numbering.not_etale_radical_of_two_eq_zero,
  SHIGURE.Diagnostic.Numbering.zeroSection,
  SHIGURE.Diagnostic.Numbering.parameterSection,
  SHIGURE.Diagnostic.Numbering.zeroSection_value,
  SHIGURE.Diagnostic.Numbering.parameterSection_value,
  SHIGURE.Diagnostic.Numbering.zeroSection_ne_parameterSection,
  SHIGURE.Diagnostic.Numbering.separated_section_eq,
  SHIGURE.Diagnostic.Numbering.card_section_separated,
  SHIGURE.Diagnostic.Numbering.evaluate_zeroSection,
  SHIGURE.Diagnostic.Numbering.evaluate_parameterSection,
  SHIGURE.Diagnostic.Numbering.evaluate_zeroSection_ne_parameterSection,
  SHIGURE.Diagnostic.Numbering.separated_fiber_eq,
  SHIGURE.Diagnostic.Numbering.nonempty_separated_order,
  SHIGURE.Diagnostic.Numbering.monodromy_separated,
  SHIGURE.Diagnostic.Numbering.etale_root_projection,
  SHIGURE.Diagnostic.Numbering.card_fiber_eq_ncard_values,
  SHIGURE.Diagnostic.Numbering.values_separated,
  SHIGURE.Diagnostic.Numbering.values_radical,
  SHIGURE.Diagnostic.Numbering.radical_ne_neg,
  SHIGURE.Diagnostic.Numbering.card_fiber_separated,
  SHIGURE.Diagnostic.Numbering.card_fiber_radical,
  SHIGURE.Diagnostic.Numbering.existsUnique_radical_of_two_eq_zero,
  SHIGURE.Diagnostic.Numbering.card_fiber_radical_of_two_eq_zero,
  SHIGURE.Diagnostic.Numbering.parameter,
  SHIGURE.Diagnostic.Numbering.parameter_unit,
  SHIGURE.Diagnostic.Numbering.sq_ne_parameter,
  SHIGURE.Diagnostic.Numbering.section_test
]

end SHIGURE.AxiomAudit.Part5NumberLaurent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5NumberLaurent
