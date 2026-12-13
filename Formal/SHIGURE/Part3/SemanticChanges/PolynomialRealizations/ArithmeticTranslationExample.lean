import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticNaturalTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextExamples

/-! # A translated quantity changes the coefficient required by an arithmetic Law -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTranslationExample

open RealizationFamilies NaturalInterpretationContextExamples

/-- Test homogeneity on an input occurring twice in the same sum. -/
def homogeneous (n : ℤ) : PolynomialLaw ℤ presentation.theory.signature [.state] .state where
  left := .quantity () (fun i => .add (.var i.2) (.var i.2))
  right := .smul n (.quantity () (fun i => .var i.2))

/-- The replacement q(q(x)) quadruples the degree of the original variable. -/
theorem quartic :
    (model.interpretationPullback interpretation).val.satisfiesLaw
      (RingHom.id ℤ) (homogeneous 16) := by
  rw [NaturalModel.satisfiesLaw_interpretation_iff]
  intro S _ _ x
  funext j
  change ((x .here 0 + x .here 0) ^ 2) ^ 2 =
    algebraMap ℤ S 16 * ((x .here 0) ^ 2) ^ 2
  rw [← two_mul, mul_pow, mul_pow]
  norm_num

/-- The old quadratic scaling factor fails after the nested translation. -/
theorem old_factor_fails :
    ¬ (model.interpretationPullback interpretation).val.satisfiesLaw
      (RingHom.id ℤ) (homogeneous 4) := by
  rw [NaturalModel.satisfiesLaw_interpretation_iff]
  intro h
  have e := congrFun (h ℤ ⟨fun _ _ => 1⟩) 0
  change (((1 : ℤ) + 1) ^ 2) ^ 2 = algebraMap ℤ ℤ 4 * (1 ^ 2) ^ 2 at e
  norm_num at e

end SHIGURE.PolynomialRealizations.ArithmeticTranslationExample
