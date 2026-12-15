import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.FittingComparison
import Formal.SHIGURE.Part4.HomologicalFoundations.FittingExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.FittingIdeal
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorEquiv
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorExtend
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorIdeal
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorProduct
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorStabilize
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorTensor

/-! # Kernel audit for Lemma C.11 and Fitting ideals -/

namespace SHIGURE.AxiomAudit.Part4Fitting

/-- The C.11 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Fitting.compare_covers,
  SHIGURE.Fitting.presentation_independent,
  SHIGURE.Fitting.transpose_presentation,
  SHIGURE.Fitting.fittingIdeal_zero,
  SHIGURE.Fitting.fittingIdeal_free_one,
  SHIGURE.Fitting.prime_field_no_lift,
  SHIGURE.Fitting.exists_presentation,
  SHIGURE.Fitting.exists_value,
  SHIGURE.Fitting.fittingIdeal,
  SHIGURE.Fitting.fittingIdeal_eq,
  SHIGURE.Fitting.fittingIdeal_baseChange,
  SHIGURE.Fitting.minors_le_of_equiv,
  SHIGURE.Fitting.minors_of_equiv,
  SHIGURE.Fitting.extend,
  SHIGURE.Fitting.extend_none_none,
  SHIGURE.Fitting.extend_none_some,
  SHIGURE.Fitting.extend_some_none,
  SHIGURE.Fitting.extend_some_some,
  SHIGURE.Fitting.minors_extend,
  SHIGURE.Fitting.minors,
  SHIGURE.Fitting.minor_mem,
  SHIGURE.Fitting.minors_le,
  SHIGURE.Fitting.ofMatrix,
  SHIGURE.Fitting.ofMatrix_eq_minors,
  SHIGURE.Fitting.minors_zero,
  SHIGURE.Fitting.ofMatrix_top,
  SHIGURE.Fitting.minors_embeddings,
  SHIGURE.Fitting.minors_eq_bot,
  SHIGURE.Fitting.minors_map,
  SHIGURE.Fitting.singleton,
  SHIGURE.Fitting.unit_relation,
  SHIGURE.Fitting.zero_relation,
  SHIGURE.Fitting.minors_transpose,
  SHIGURE.Fitting.minors_mul_le_right,
  SHIGURE.Fitting.minors_mul_le_left,
  SHIGURE.Fitting.splitLast,
  SHIGURE.Fitting.splitLast_extend,
  SHIGURE.Fitting.exact_extend,
  SHIGURE.Fitting.ofMatrix_extend,
  SHIGURE.Fitting.stabilize,
  SHIGURE.Fitting.mulVecLin_baseChange,
  SHIGURE.Fitting.presentation_baseChange
]

end SHIGURE.AxiomAudit.Part4Fitting

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Fitting
