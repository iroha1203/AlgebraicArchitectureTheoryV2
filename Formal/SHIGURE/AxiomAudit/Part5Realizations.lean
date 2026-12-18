import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.CopyingComparison
import Formal.SHIGURE.Part5.Transport.CopyingNative
import Formal.SHIGURE.Part5.Transport.CopyingPoints
import Formal.SHIGURE.Part5.Transport.CopyingResidual
import Formal.SHIGURE.Part5.Transport.DomainTestExamples
import Formal.SHIGURE.Part5.Transport.DomainTests
import Formal.SHIGURE.Part5.Transport.ObservedInterchange
import Formal.SHIGURE.Part5.Transport.PolynomialArithmetic
import Formal.SHIGURE.Part5.Transport.PolynomialCharts
import Formal.SHIGURE.Part5.Transport.PolynomialComparison
import Formal.SHIGURE.Part5.Transport.PolynomialContexts
import Formal.SHIGURE.Part5.Transport.PolynomialDegrees
import Formal.SHIGURE.Part5.Transport.PolynomialSquare
import Formal.SHIGURE.Part5.Transport.PolynomialTests
import Formal.SHIGURE.Part5.Transport.TensorCharts
import Formal.SHIGURE.Part5.Transport.TensorClauses
import Formal.SHIGURE.Part5.Transport.TensorDomains
import Formal.SHIGURE.Part5.Transport.TensorFrames
import Formal.SHIGURE.Part5.Transport.TensorInputs
import Formal.SHIGURE.Part5.Transport.TensorLocus
import Formal.SHIGURE.Part5.Transport.TensorNamed
import Formal.SHIGURE.Part5.Transport.TensorObservation
import Formal.SHIGURE.Part5.Transport.TensorResidual
import Formal.SHIGURE.Part5.Transport.TensorUniversal
import Formal.SHIGURE.Part5.Transport.TripleInterchange

/-! # 第14章 §14.1　三方式の比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Realizations

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.copyingFamily,
  SHIGURE.Transport.copy_interchange_sort,
  SHIGURE.Transport.copy_transition,
  SHIGURE.Transport.copyingRing,
  SHIGURE.Transport.sectionRead,
  SHIGURE.Transport.copying_atoms,
  SHIGURE.Transport.copy_locus,
  SHIGURE.Transport.copy_component,
  SHIGURE.Transport.copyingNative,
  SHIGURE.Transport.point_reindex,
  SHIGURE.Transport.copy_formula,
  SHIGURE.Transport.copy_graph,
  SHIGURE.Transport.copying_residual,
  SHIGURE.Transport.copying_residual_map,
  SHIGURE.LinearDomain.Formula.kernel_tests,
  SHIGURE.LinearDomain.Formula.Compatible,
  SHIGURE.LinearDomain.Formula.named,
  SHIGURE.LinearDomain.Formula.solutions_named,
  SHIGURE.LinearDomain.Formula.compatible_named,
  SHIGURE.LinearDomain.Formula.compatible_of_flat,
  SHIGURE.LinearDomain.Formula.compare_solutions,
  SHIGURE.Transport.evaluationAtoms,
  SHIGURE.Transport.interchangeAtoms,
  SHIGURE.Transport.send_fact,
  SHIGURE.Transport.recover_fact,
  SHIGURE.Transport.polynomial_law_iff,
  SHIGURE.Transport.polynomial_value,
  SHIGURE.Transport.polynomial_residual,
  SHIGURE.Transport.polynomial_interpretation_basis,
  SHIGURE.Transport.polynomial_translation_degree_basis_iff,
  SHIGURE.Transport.polynomial_chart_coefficients,
  SHIGURE.Transport.polynomial_chart_term,
  SHIGURE.Transport.polynomial_chart_law_iff,
  SHIGURE.Transport.polynomial_chart_residual,
  SHIGURE.Transport.polynomial_family,
  SHIGURE.Transport.polynomial_interchange_sort,
  SHIGURE.Transport.polynomialRing,
  SHIGURE.Transport.polynomial_native_apply,
  SHIGURE.Transport.polynomialTestChange,
  SHIGURE.Transport.polynomial_test_change_apply,
  SHIGURE.Transport.polynomial_interchange_apply,
  SHIGURE.Transport.polynomial_context_square,
  SHIGURE.Transport.polynomial_degree_iff_cover,
  SHIGURE.Transport.polynomial_bounded_descent,
  SHIGURE.Transport.polynomial_degree_iff_chart,
  SHIGURE.Transport.polynomial_law_iff_cover_algebras,
  SHIGURE.Transport.polynomial_spec_chart_coefficients,
  SHIGURE.Transport.polynomial_native_square,
  SHIGURE.Transport.polynomialTestIso,
  SHIGURE.Transport.polynomial_test_apply,
  SHIGURE.Transport.polynomial_graph_iff,
  SHIGURE.Transport.polynomial_formula_iff,
  SHIGURE.Transport.polynomial_atom_interchange,
  SHIGURE.Transport.polynomial_atoms,
  SHIGURE.Transport.tensorChart_cover,
  SHIGURE.Transport.tensorChart_glue_iff,
  SHIGURE.Transport.tensor_interchange_onSort,
  SHIGURE.Transport.tensor_interchange_glue_iff,
  SHIGURE.Transport.TensorClauses,
  SHIGURE.Transport.TensorClauses.original,
  SHIGURE.Transport.TensorClauses.recomputed,
  SHIGURE.Transport.TensorClauses.square,
  SHIGURE.Transport.TensorClauses.comparison,
  SHIGURE.Transport.tensorPartialAt,
  SHIGURE.Transport.tensorPartialAt_apply,
  SHIGURE.Transport.extendTensorAt,
  SHIGURE.Transport.tensor_comap_injective,
  SHIGURE.Transport.tensor_named_injective,
  SHIGURE.Transport.tensor_named_point,
  SHIGURE.Transport.tensor_named_mem_iff,
  SHIGURE.Transport.tensor_named_value,
  SHIGURE.Transport.tensor_named_square,
  SHIGURE.Transport.tensorFrame,
  SHIGURE.Transport.tensorFrame_tmul,
  SHIGURE.Transport.tensorFrame_mkQ,
  SHIGURE.Transport.tensorFrame_change,
  SHIGURE.Transport.tensorFrame_change_column,
  SHIGURE.Transport.tensorChart,
  SHIGURE.Transport.tensorChart_tmul,
  SHIGURE.Transport.tensorChart_cocycle,
  SHIGURE.Transport.collect_coefficients,
  SHIGURE.Transport.distribute_coefficient,
  SHIGURE.Transport.tensor_locus,
  SHIGURE.Transport.tensor_locus_equiv,
  SHIGURE.Transport.tensor_locus_graph,
  SHIGURE.Transport.tensor_named_relation_iff,
  SHIGURE.Transport.tensor_named_graph_iff,
  SHIGURE.Transport.tensor_named_split_relation,
  SHIGURE.Transport.tensor_split_admits,
  SHIGURE.Transport.tensor_named_split,
  SHIGURE.Transport.extendTensorMapAt,
  SHIGURE.Transport.extendTensorMapAt_onSort,
  SHIGURE.Transport.extendTensorDiagramAt,
  SHIGURE.Transport.tensorNamedIso,
  SHIGURE.Transport.tensorNamedIso_onSort,
  SHIGURE.Transport.tensorState,
  SHIGURE.Transport.tensorRead,
  SHIGURE.Transport.tensorFamily,
  SHIGURE.Transport.tensor_atoms,
  SHIGURE.Transport.tensor_scalar_eval,
  SHIGURE.Transport.tensor_translation_eval,
  SHIGURE.Transport.tensor_residual,
  SHIGURE.Transport.native_tensor_law,
  SHIGURE.Transport.coefficient_triple,
  SHIGURE.Transport.theory_triple
]

end SHIGURE.AxiomAudit.Part5Realizations

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Realizations
