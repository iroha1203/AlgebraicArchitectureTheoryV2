import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveComplex
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDerivation
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDual
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.NaivePolynomial
import Formal.SHIGURE.Part4.HomologicalFoundations.NaivePull

/-! # Kernel audit for the two-term complex and comparison in Lemma C.1 -/

namespace SHIGURE.AxiomAudit.Part4Conormal

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Conormal.term,
  SHIGURE.Conormal.differential,
  SHIGURE.Conormal.complex,
  SHIGURE.Conormal.complex_d,
  SHIGURE.Conormal.complex_d_mk,
  SHIGURE.Conormal.component,
  SHIGURE.Conormal.map,
  SHIGURE.Conormal.map_f_zero,
  SHIGURE.Conormal.map_f_one,
  SHIGURE.Conormal.ext,
  SHIGURE.Conormal.map_id,
  SHIGURE.Conormal.map_comp,
  SHIGURE.Conormal.difference_formula,
  SHIGURE.Conormal.homotopy,
  SHIGURE.Conormal.equiv,
  SHIGURE.Conormal.presentationEquiv,
  SHIGURE.Conormal.ker_dual,
  SHIGURE.Conormal.kernelEquivKaehler,
  SHIGURE.Conormal.kernelEquiv,
  SHIGURE.Conormal.kernelEquiv_symm_apply,
  SHIGURE.Conormal.kernelEquiv_symm_tmul_D,
  SHIGURE.Conormal.kernelEquiv_apply_algebraMap,
  SHIGURE.Conormal.pullKernel,
  SHIGURE.Conormal.kernelEquiv_natural,
  SHIGURE.Conormal.dual,
  SHIGURE.Conormal.dual_apply,
  SHIGURE.Conormal.Obstruction,
  SHIGURE.Conormal.obstruction,
  SHIGURE.Conormal.obstruction_zero_iff,
  SHIGURE.Conormal.point,
  SHIGURE.Conormal.collapse,
  SHIGURE.Conormal.collapse_ne,
  SHIGURE.Conormal.collapseHomotopy,
  SHIGURE.Conormal.collapse_homology,
  SHIGURE.Conormal.polynomial,
  SHIGURE.Conormal.polynomial_kernel,
  SHIGURE.Conormal.relation_surjective,
  SHIGURE.Conormal.relation_eq_iff,
  SHIGURE.Conormal.polynomialBasis,
  SHIGURE.Conormal.polynomial_d_mk,
  SHIGURE.Conormal.polynomial_d_square,
  SHIGURE.Conormal.obstruction_surjective,
  SHIGURE.Conormal.pull,
  SHIGURE.Conormal.pull_obstruction,
  SHIGURE.Conormal.pull_id,
  SHIGURE.Conormal.pull_comp,
  SHIGURE.Conormal.pull_eq,
  SHIGURE.Conormal.pullEquiv,
  SHIGURE.Conormal.presentationPullEquiv,
  SHIGURE.Conormal.presentationPullEquiv_obstruction
]

end SHIGURE.AxiomAudit.Part4Conormal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Conormal
