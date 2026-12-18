import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.FlatDomains
import Formal.SHIGURE.Part5.Transport.FlatValues
import Formal.SHIGURE.Part5.Transport.IntegralLines
import Formal.SHIGURE.Part5.Transport.IntersectionCriterion
import Formal.SHIGURE.Part5.Transport.LinearFormula
import Formal.SHIGURE.Part5.Transport.TorsionExample
import Formal.SHIGURE.Part5.Transport.ValueComposition
import Formal.SHIGURE.Part5.Transport.ValueDescent
import Formal.SHIGURE.Part5.Transport.ValueExamples

/-! # 第14章 §14.6　線形定義域と値写像の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5LinearDomains

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LinearDomain.range_baseChange,
  SHIGURE.LinearDomain.baseChange_map,
  SHIGURE.LinearDomain.ker_baseChange,
  SHIGURE.LinearDomain.baseChange_inf,
  SHIGURE.LinearDomain.baseChange_iInf,
  SHIGURE.LinearDomain.imageEquiv,
  SHIGURE.LinearDomain.imageEquiv_apply,
  SHIGURE.LinearDomain.range_domainConnecting_eq_bot,
  SHIGURE.LinearDomain.existsUnique_value,
  SHIGURE.Intersection.integralLineQuotient,
  SHIGURE.Intersection.integralLineQuotients_free,
  SHIGURE.Intersection.integralLinesSumQuotient,
  SHIGURE.Intersection.planeModTwo,
  SHIGURE.Intersection.integralLines_mod_two,
  SHIGURE.Intersection.integralLinesGainEquiv,
  SHIGURE.Intersection.integralLines_gain_finrank,
  SHIGURE.Intersection.integralLines_tor_source,
  SHIGURE.Intersection.integralLines_torMap_zero,
  SHIGURE.Intersection.integralLinesCokerEquiv,
  SHIGURE.Intersection.integralLinesTorTargetEquiv,
  SHIGURE.Intersection.integralLines_torMap_not_surjective,
  SHIGURE.Intersection.gain_subsingleton_iff,
  SHIGURE.Intersection.baseChange_inf_iff_surjective,
  SHIGURE.LinearDomain.Formula,
  SHIGURE.LinearDomain.Formula.solutions,
  SHIGURE.LinearDomain.Formula.mem_equal_iff,
  SHIGURE.LinearDomain.Formula.mem_allOf_iff,
  SHIGURE.LinearDomain.Formula.mem_existsIn_iff,
  SHIGURE.LinearDomain.Formula.extended,
  SHIGURE.LinearDomain.Formula.mem_extended_existsIn_iff,
  SHIGURE.LinearDomain.Formula.solutions_baseChange,
  SHIGURE.LinearDomain.Formula.extended_coordinates,
  SHIGURE.LinearDomain.Formula.value_on_extended,
  SHIGURE.Intersection.connecting_modTwo_bijective,
  SHIGURE.Intersection.torsionTargetEquiv,
  SHIGURE.Intersection.torsion_target_nontrivial,
  SHIGURE.Intersection.torsion_difference_surjective,
  SHIGURE.Intersection.torsion_coker_subsingleton,
  SHIGURE.Intersection.torsion_gain_subsingleton,
  SHIGURE.LinearDomain.baseChange_le_of_le,
  SHIGURE.LinearDomain.flatValue,
  SHIGURE.LinearDomain.flatValue_imageEquiv,
  SHIGURE.LinearDomain.flatValue_comp,
  SHIGURE.LinearDomain.flatValue_subtype,
  SHIGURE.LinearDomain.flatValue_domRestrict,
  SHIGURE.LinearDomain.flatValue_codRestrict_apply,
  SHIGURE.LinearDomain.flatValue_mem_baseChange,
  SHIGURE.LinearDomain.flatValue_comp_codRestrict,
  SHIGURE.LinearDomain.flatValue_comp_inclusion,
  SHIGURE.LinearDomain.domainSequence,
  SHIGURE.LinearDomain.domainSequence_shortExact,
  SHIGURE.LinearDomain.domainConnecting,
  SHIGURE.LinearDomain.baseChange_subtype_eq_zero_iff,
  SHIGURE.LinearDomain.existsUnique_value_iff,
  SHIGURE.LinearDomain.exists_value_iff,
  SHIGURE.LinearDomain.halve,
  SHIGURE.LinearDomain.halve_twice,
  SHIGURE.LinearDomain.even_inclusion_zero,
  SHIGURE.LinearDomain.even_domain_zero,
  SHIGURE.LinearDomain.halve_baseChange_bijective,
  SHIGURE.LinearDomain.halve_not_descends,
  SHIGURE.LinearDomain.even_inclusion_descends
]

end SHIGURE.AxiomAudit.Part5LinearDomains

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5LinearDomains
