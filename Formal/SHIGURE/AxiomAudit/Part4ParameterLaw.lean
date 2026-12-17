import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ParameterLawCoefficient
import Formal.SHIGURE.Part4.Ariadne.ParameterLawCore
import Formal.SHIGURE.Part4.Ariadne.ParameterLawEdge
import Formal.SHIGURE.Part4.Ariadne.ParameterLawEquations
import Formal.SHIGURE.Part4.Ariadne.ParameterLawExample
import Formal.SHIGURE.Part4.Ariadne.ParameterLawFace
import Formal.SHIGURE.Part4.Ariadne.ParameterLawFixed
import Formal.SHIGURE.Part4.Ariadne.ParameterLawLocusExample
import Formal.SHIGURE.Part4.Ariadne.ParameterLawRealize
import Formal.SHIGURE.Part4.Ariadne.ParameterLawScript
import Formal.SHIGURE.Part4.Ariadne.ParameterLawWord

/-! # Kernel audit for primitive affine equations in Theorem 11.11 -/

namespace SHIGURE.AxiomAudit.Part4ParameterLaw

/-- The Section 11.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineFamily.vanishes_iff_coefficients,
  SHIGURE.Ariadne.AffineFamily.zeroFiberEquiv,
  SHIGURE.Ariadne.AffineFamily.zeroFiberEquiv_apply,
  SHIGURE.Ariadne.AffineFamily.zeroFiberEquiv_symm_apply,
  SHIGURE.Ariadne.AffineFamily.coreTest,
  SHIGURE.Ariadne.AffineFamily.coreTest_iff,
  SHIGURE.Ariadne.AffineFamily.coreTest_actual,
  SHIGURE.Ariadne.AffineFamily.fixedTest,
  SHIGURE.Ariadne.AffineFamily.fixedTest_iff,
  SHIGURE.Ariadne.AffineFamily.ref,
  SHIGURE.Ariadne.AffineFamily.ref_apply,
  SHIGURE.Ariadne.AffineFamily.ref_linear,
  SHIGURE.Ariadne.AffineFamily.core,
  SHIGURE.Ariadne.AffineFamily.core_cons,
  SHIGURE.Ariadne.AffineFamily.word_linear,
  SHIGURE.Ariadne.AffineFamily.equations,
  SHIGURE.Ariadne.AffineFamily.locus,
  SHIGURE.Ariadne.AffineFamily.mem_locus,
  SHIGURE.Ariadne.AffineFamily.Loops.unit,
  SHIGURE.Ariadne.AffineFamily.Loops.test,
  SHIGURE.Ariadne.AffineFamily.compareAt,
  SHIGURE.Ariadne.AffineFamily.defect,
  SHIGURE.Ariadne.AffineFamily.defect_apply,
  SHIGURE.Ariadne.AffineFamily.align_iff,
  SHIGURE.Ariadne.AffineFamily.actual,
  SHIGURE.Ariadne.AffineFamily.defect_eq,
  SHIGURE.Ariadne.AffineFamily.fixed_iff,
  SHIGURE.Ariadne.AffineFamily.transport,
  SHIGURE.Ariadne.AffineFamily.Loops.parameters,
  SHIGURE.Ariadne.AffineFamily.Loops.parameter_iff,
  SHIGURE.Ariadne.AffineFamily.Loops.empty,
  SHIGURE.Ariadne.AffineFamily.Loops.translated,
  SHIGURE.Ariadne.AffineFamily.aligned,
  SHIGURE.Ariadne.AffineFamily.realize,
  SHIGURE.Ariadne.AffineFamily.realize_laws,
  SHIGURE.Ariadne.AffineFamily.locus_test,
  SHIGURE.Ariadne.AffineFamily.contribution,
  SHIGURE.Ariadne.AffineFamily.contribution_eq_offset,
  SHIGURE.Ariadne.AffineFamily.comparisonSum,
  SHIGURE.Ariadne.AffineFamily.comparisonSum_eq_replay,
  SHIGURE.Ariadne.AffineFamily.balance,
  SHIGURE.Ariadne.AffineFamily.balance_apply,
  SHIGURE.Ariadne.AffineFamily.paste_eq,
  SHIGURE.Ariadne.AffineFamily.coherent_iff,
  SHIGURE.Ariadne.AffineFamily.push,
  SHIGURE.Ariadne.AffineFamily.push_apply,
  SHIGURE.Ariadne.AffineFamily.drift,
  SHIGURE.Ariadne.AffineFamily.drift_cons,
  SHIGURE.Ariadne.AffineFamily.drift_eq,
  SHIGURE.Ariadne.AffineFamily.drift_comp
]

end SHIGURE.AxiomAudit.Part4ParameterLaw

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ParameterLaw
