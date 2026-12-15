import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportChart
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportCoefficient
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportDegree
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportIdeal
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportIntersection
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportLaw
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportOrders
import Formal.SHIGURE.Part4.DeformationsObstructions.SupportProducts

/-! # Kernel audit for the partial change criterion of Theorem 12.11 -/

namespace SHIGURE.AxiomAudit.Part4Support

/-- The Theorem 12.11 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PartialChange.retain,
  SHIGURE.PartialChange.retain_of_mem,
  SHIGURE.PartialChange.retain_of_notMem,
  SHIGURE.PartialChange.retain_eq,
  SHIGURE.PartialChange.retain_eq_zero,
  SHIGURE.PartialChange.retain_monomial,
  SHIGURE.PartialChange.coeff_retain,
  SHIGURE.PartialChange.retain_zero_iff,
  SHIGURE.PartialChange.all_restrictions_iff,
  SHIGURE.PartialChange.mem_squarefree_iff,
  SHIGURE.PartialChange.partial_change_iff,
  SHIGURE.PartialChange.all_parameters_iff,
  SHIGURE.PartialChange.minSupportSize,
  SHIGURE.PartialChange.vanishingOrder,
  SHIGURE.PartialChange.le_minSupportSize_iff,
  SHIGURE.PartialChange.le_vanishingOrder_iff,
  SHIGURE.PartialChange.minSupportSize_le_vanishingOrder,
  SHIGURE.PartialChange.orders_monomial,
  SHIGURE.PartialChange.support_two_monomials,
  SHIGURE.PartialChange.orders_two_monomials,
  SHIGURE.PartialChange.two_changes,
  SHIGURE.PartialChange.mixed_violation,
  SHIGURE.PartialChange.squarefreeIdeal,
  SHIGURE.PartialChange.prod_mem,
  SHIGURE.PartialChange.squarefreeIdeal_top_degree,
  SHIGURE.PartialChange.iInf_omitted,
  SHIGURE.PartialChange.threshold_iff,
  SHIGURE.PartialChange.omitted,
  SHIGURE.PartialChange.mem_omitted,
  SHIGURE.PartialChange.ker_retain,
  SHIGURE.PartialChange.ker_killCompl,
  SHIGURE.PartialChange.restrictCandidate,
  SHIGURE.PartialChange.chartIdeal,
  SHIGURE.PartialChange.all_laws_iff,
  SHIGURE.PartialChange.chartIdeal_le_iff,
  SHIGURE.PartialChange.orders_X_pow,
  SHIGURE.PartialChange.orders_square_cube,
  SHIGURE.PartialChange.orders_mu_delta,
  SHIGURE.PartialChange.orders_rho_zero,
  SHIGURE.PartialChange.translate_rho_one,
  SHIGURE.PartialChange.orders_rho_one,
  SHIGURE.PartialChange.large_monomial_mem,
  SHIGURE.PartialChange.retain_of_mem_squarefree
]

end SHIGURE.AxiomAudit.Part4Support

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Support
