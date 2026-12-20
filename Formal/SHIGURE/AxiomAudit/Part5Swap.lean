import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Numbering.SwapAction
import Formal.SHIGURE.Part5.Numbering.SwapCriterion
import Formal.SHIGURE.Part5.Numbering.SwapExact
import Formal.SHIGURE.Part5.Numbering.SwapGeometry
import Formal.SHIGURE.Part5.Numbering.SwapProjector
import Formal.SHIGURE.Part5.Numbering.SwapTest
import Formal.SHIGURE.Part5.Numbering.SwapTwo

/-! # 例D.10 の交換作用と不変部分の完全性の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Swap

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Swap.exchange,
  SHIGURE.Diagnostic.Swap.exchange_apply,
  SHIGURE.Diagnostic.Swap.exchange_involutive,
  SHIGURE.Diagnostic.Swap.fixed,
  SHIGURE.Diagnostic.Swap.anti,
  SHIGURE.Diagnostic.Swap.mem_fixed,
  SHIGURE.Diagnostic.Swap.mem_anti,
  SHIGURE.Diagnostic.Swap.fixed_iff,
  SHIGURE.Diagnostic.Swap.isUnit_two_of_sup_eq_top,
  SHIGURE.Diagnostic.Swap.isCompl_exchange_iff,
  SHIGURE.Diagnostic.Swap.fixedMap,
  SHIGURE.Diagnostic.Swap.fixedMap_apply,
  SHIGURE.Diagnostic.Swap.fixedMap_injective,
  SHIGURE.Diagnostic.Swap.mem_range_fixedMap_iff,
  SHIGURE.Diagnostic.Swap.fixedMap_surjective,
  SHIGURE.Diagnostic.Swap.fixedMap_exact,
  SHIGURE.Diagnostic.Numbering.permute_radical,
  SHIGURE.Diagnostic.Swap.fixedProj,
  SHIGURE.Diagnostic.Swap.antiProj,
  SHIGURE.Diagnostic.Swap.fixedProj_apply,
  SHIGURE.Diagnostic.Swap.antiProj_apply,
  SHIGURE.Diagnostic.Swap.fixedProj_add_antiProj,
  SHIGURE.Diagnostic.Swap.ker_fixedProj,
  SHIGURE.Diagnostic.Swap.isProj_fixedProj,
  SHIGURE.Diagnostic.Swap.isProj_antiProj,
  SHIGURE.Diagnostic.Swap.orthogonal_idempotents,
  SHIGURE.Diagnostic.Swap.isCompl_fixed_anti,
  SHIGURE.Diagnostic.Swap.decompose,
  SHIGURE.Diagnostic.Swap.decompose_apply,
  SHIGURE.Diagnostic.Swap.decompose_symm_apply,
  SHIGURE.Diagnostic.Swap.decompose_exchange,
  SHIGURE.Diagnostic.Swap.fixed_test,
  SHIGURE.Diagnostic.Swap.anti_two,
  SHIGURE.Diagnostic.Swap.not_anti_rat,
  SHIGURE.Diagnostic.Swap.fixed_eq_anti_two,
  SHIGURE.Diagnostic.Swap.sumTwo,
  SHIGURE.Diagnostic.Swap.sumTwo_apply,
  SHIGURE.Diagnostic.Swap.sumTwo_equivariant,
  SHIGURE.Diagnostic.Swap.sumTwo_surjective,
  SHIGURE.Diagnostic.Swap.map_sumTwo_fixed,
  SHIGURE.Diagnostic.Swap.sumTwo_not_surjOn_fixed,
  SHIGURE.Diagnostic.Swap.not_surjective_fixedMap_sumTwo
]

end SHIGURE.AxiomAudit.Part5Swap

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Swap
