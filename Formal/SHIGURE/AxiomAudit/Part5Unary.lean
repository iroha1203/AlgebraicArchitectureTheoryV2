import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Spectral.Unary
import Formal.SHIGURE.Part5.Spectral.UnaryChange
import Formal.SHIGURE.Part5.Spectral.UnaryNatural
import Formal.SHIGURE.Part5.Spectral.UnarySections
import Formal.SHIGURE.Part5.Spectral.UnaryTest

/-! # 構成D.7・16.31 の原始単項式の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Unary

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Spectral.Unary,
  SHIGURE.Diagnostic.Spectral.fixedArgs,
  SHIGURE.Diagnostic.Spectral.Unary.eval,
  SHIGURE.Diagnostic.Spectral.fixedArgs_of_ne,
  SHIGURE.Diagnostic.Spectral.Unary.eval_slot,
  SHIGURE.Diagnostic.Spectral.Unary.eval_comp,
  SHIGURE.Diagnostic.Spectral.Unary.eval_add,
  SHIGURE.Diagnostic.Spectral.Unary.eval_smul,
  SHIGURE.Diagnostic.Spectral.Unary.eval_pullbackSection,
  SHIGURE.Diagnostic.Spectral.Unary.pullback_sheafMap,
  SHIGURE.RealizationFamilies.PolynomialTerm.eval_semilinear,
  SHIGURE.Diagnostic.Spectral.fixedArgs_semilinear_of_ne,
  SHIGURE.Diagnostic.Spectral.Unary.eval_semilinear,
  SHIGURE.Diagnostic.Spectral.Unary.eval_map,
  SHIGURE.Diagnostic.Spectral.Unary.eval_sections_restrict,
  SHIGURE.Diagnostic.Spectral.Unary.sheafMap,
  SHIGURE.Diagnostic.Spectral.Unary.sheafMap_app,
  SHIGURE.Diagnostic.Spectral.Unary.sheafMap_naturality,
  SHIGURE.Diagnostic.Spectral.single,
  SHIGURE.Diagnostic.Spectral.eval_single,
  SHIGURE.Diagnostic.Spectral.eval_square_iff,
  SHIGURE.Diagnostic.Spectral.square_test
]

end SHIGURE.AxiomAudit.Part5Unary

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Unary
