import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCoefficients
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiEval
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiForms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiJacobian
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLinear
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiMultiply
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiRead
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiReadTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiStep
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSum
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSymmetry

/-! # Kernel audit for the mixed coefficients of Setting 12.15 -/

namespace SHIGURE.AxiomAudit.Part4MultiExpansion

/-- The Setting 12.15 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.exists_terms,
  SHIGURE.Mixed.terms,
  SHIGURE.Mixed.symmetric,
  SHIGURE.Mixed.expands,
  SHIGURE.Mixed.pairAt,
  SHIGURE.Mixed.tripleAt,
  SHIGURE.Mixed.pairAt_apply,
  SHIGURE.Mixed.tripleAt_apply,
  SHIGURE.Mixed.Terms,
  SHIGURE.Mixed.Terms.pair,
  SHIGURE.Mixed.Terms.residual,
  SHIGURE.Mixed.Terms.pair_eq,
  SHIGURE.Mixed.Terms.residual_eq,
  SHIGURE.Mixed.Terms.Expands,
  SHIGURE.Mixed.Terms.Form,
  SHIGURE.Mixed.Terms.Form.iff_isLinearMap,
  SHIGURE.Mixed.Terms.Symmetric,
  SHIGURE.Mixed.directional,
  SHIGURE.Mixed.Terms.Form.linear,
  SHIGURE.Mixed.Terms.Form.zero,
  SHIGURE.Mixed.Terms.Symmetric.second_right,
  SHIGURE.Mixed.Terms.Symmetric.third_middle,
  SHIGURE.Mixed.Terms.Symmetric.third_right,
  SHIGURE.Mixed.Terms.next_pair,
  SHIGURE.Mixed.Terms.Expands.nextTerm,
  SHIGURE.Mixed.read_pair,
  SHIGURE.Mixed.read_triple,
  SHIGURE.Mixed.terms_unique,
  SHIGURE.Mixed.Test.binary,
  SHIGURE.Mixed.Test.ternary,
  SHIGURE.Mixed.Test.constant_not_form,
  SHIGURE.Mixed.Test.not_symmetric,
  SHIGURE.Mixed.Test.missing_direction,
  SHIGURE.Mixed.Terms.empty,
  SHIGURE.Mixed.Terms.plus,
  SHIGURE.Mixed.Terms.nextTerm,
  SHIGURE.Mixed.Terms.empty_d,
  SHIGURE.Mixed.Terms.empty_b,
  SHIGURE.Mixed.Terms.empty_c,
  SHIGURE.Mixed.Terms.plus_d,
  SHIGURE.Mixed.Terms.plus_b,
  SHIGURE.Mixed.Terms.plus_c,
  SHIGURE.Mixed.Terms.nextTerm_d,
  SHIGURE.Mixed.Terms.nextTerm_b,
  SHIGURE.Mixed.Terms.nextTerm_c,
  SHIGURE.Mixed.Terms.empty_expands,
  SHIGURE.Mixed.Terms.Expands.plus,
  SHIGURE.Mixed.Terms.empty_symmetric,
  SHIGURE.Mixed.Terms.Symmetric.plus,
  SHIGURE.Mixed.Terms.Symmetric.nextTerm
]

end SHIGURE.AxiomAudit.Part4MultiExpansion

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiExpansion
