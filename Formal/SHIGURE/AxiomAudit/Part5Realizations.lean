import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.CopyingComparison
import Formal.SHIGURE.Part5.Transport.CopyingNative
import Formal.SHIGURE.Part5.Transport.CopyingPoints
import Formal.SHIGURE.Part5.Transport.CopyingResidual
import Formal.SHIGURE.Part5.Transport.CopyingScalar
import Formal.SHIGURE.Part5.Transport.CopyingScalarOverlap
import Formal.SHIGURE.Part5.Transport.CopyingScalarSections
import Formal.SHIGURE.Part5.Transport.CopyingSelection
import Formal.SHIGURE.Part5.Transport.ObservedInterchange
import Formal.SHIGURE.Part5.Transport.PolynomialArithmetic
import Formal.SHIGURE.Part5.Transport.PolynomialCharts
import Formal.SHIGURE.Part5.Transport.PolynomialComparison
import Formal.SHIGURE.Part5.Transport.PolynomialContexts
import Formal.SHIGURE.Part5.Transport.PolynomialDegrees
import Formal.SHIGURE.Part5.Transport.PolynomialRealizationFree
import Formal.SHIGURE.Part5.Transport.PolynomialRealizationModules
import Formal.SHIGURE.Part5.Transport.PolynomialSelection
import Formal.SHIGURE.Part5.Transport.PolynomialSquare
import Formal.SHIGURE.Part5.Transport.PolynomialTests
import Formal.SHIGURE.Part5.Transport.SelectionTransport
import Formal.SHIGURE.Part5.Transport.TensorCharts
import Formal.SHIGURE.Part5.Transport.TensorFrames
import Formal.SHIGURE.Part5.Transport.TensorInputs
import Formal.SHIGURE.Part5.Transport.TensorObservation
import Formal.SHIGURE.Part5.Transport.TensorResidual
import Formal.SHIGURE.Part5.Transport.TensorSelection
import Formal.SHIGURE.Part5.Transport.TensorUniversal
import Formal.SHIGURE.Part5.Transport.TensorValueExample
import Formal.SHIGURE.Part5.Transport.TensorValues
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
  SHIGURE.Transport.copyComponent,
  SHIGURE.Transport.copyingNative,
  SHIGURE.Transport.point_reindex,
  SHIGURE.Transport.copy_formula,
  SHIGURE.Transport.copy_graph,
  SHIGURE.Transport.copying_residual,
  SHIGURE.Transport.copying_residual_map,
  SHIGURE.Transport.copyingScalar,
  SHIGURE.Transport.copyingScalar_sum,
  SHIGURE.Transport.copyingScalar_map,
  SHIGURE.Transport.copying_labelCoefficients_comap,
  SHIGURE.Transport.copyingScalar_change,
  SHIGURE.Transport.copyingScalar_sub,
  SHIGURE.Transport.copyingScalar_pullback_residual,
  SHIGURE.Transport.copyingScalar_change_residual,
  SHIGURE.Transport.copyingTransition,
  SHIGURE.Transport.copyingTransition_apply,
  SHIGURE.Transport.copyingChartInput_values,
  SHIGURE.Transport.copyingTransition_values,
  SHIGURE.Transport.copyingCommonChart,
  SHIGURE.Transport.copyingScalar_overlap_residual,
  SHIGURE.Transport.copyingSectionRestriction,
  SHIGURE.Transport.copyingChartInput,
  SHIGURE.Transport.copyingChartInput_restrict,
  SHIGURE.Transport.copyingAffineTestMap,
  SHIGURE.Transport.copyingAffineInput,
  SHIGURE.Transport.copyingAffineInput_eq_comap,
  SHIGURE.Transport.copyingScalar_local_residual,
  SHIGURE.Transport.copying_selected,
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
  SHIGURE.Transport.polynomial_free_realization_apply,
  SHIGURE.Transport.polynomial_free_realization_test,
  SHIGURE.Transport.polynomialModule,
  SHIGURE.Transport.polynomialModuleIso,
  SHIGURE.Transport.polynomialScalarExtension,
  SHIGURE.Transport.polynomial_realization_scalar,
  SHIGURE.Transport.polynomial_selected,
  SHIGURE.Transport.polynomial_native_square,
  SHIGURE.Transport.polynomialTestIso,
  SHIGURE.Transport.polynomial_test_apply,
  SHIGURE.Transport.polynomial_graph_iff,
  SHIGURE.Transport.polynomial_formula_iff,
  SHIGURE.Transport.polynomial_atom_interchange,
  SHIGURE.Transport.polynomial_atoms,
  SHIGURE.Transport.selected_fact,
  SHIGURE.Transport.selected_input,
  SHIGURE.Transport.selected_law,
  SHIGURE.Transport.previousWitness,
  SHIGURE.Transport.selected_witness,
  SHIGURE.Transport.readingIso,
  SHIGURE.Transport.tensorChart_cover,
  SHIGURE.Transport.tensorChart_glue_iff,
  SHIGURE.Transport.tensor_interchange_onSort,
  SHIGURE.Transport.tensor_interchange_glue_iff,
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
  SHIGURE.Transport.tensorState,
  SHIGURE.Transport.tensorRead,
  SHIGURE.Transport.tensorFamily,
  SHIGURE.Transport.tensor_atoms,
  SHIGURE.Transport.tensor_scalar_eval,
  SHIGURE.Transport.tensor_translation_eval,
  SHIGURE.Transport.tensor_residual,
  SHIGURE.Transport.tensor_selected,
  SHIGURE.Transport.native_tensor_law,
  SHIGURE.Transport.quantitySignature,
  SHIGURE.Transport.integerQuantity,
  SHIGURE.Transport.quantityIdentity,
  SHIGURE.Transport.integer_quantity_nonzero,
  SHIGURE.Transport.tensorScalar,
  SHIGURE.Transport.tensorScalar_unit,
  SHIGURE.Transport.tensor_sort_eval,
  SHIGURE.Transport.tensor_sort_residual,
  SHIGURE.Transport.tensor_quantity_scalar,
  SHIGURE.Transport.tensor_term_residual,
  SHIGURE.Transport.coefficient_triple,
  SHIGURE.Transport.theory_triple
]

end SHIGURE.AxiomAudit.Part5Realizations

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Realizations
