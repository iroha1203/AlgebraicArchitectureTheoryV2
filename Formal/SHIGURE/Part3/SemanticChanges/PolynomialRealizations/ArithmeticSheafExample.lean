import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheaf
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBasicExamples

/-! # An arithmetic Law and a failure on actual sections over Spec ℤ -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticSheafExample

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies
  ActualModelExamples SheafPolynomialBasicExamples

/-- The same state variable occurs twice, without extra signature symbols. -/
def law (n : ℤ) : PolynomialLaw ℤ signature [.state] .state where
  left := .add (.var .here) (.var .here)
  right := .smul n (.var .here)

/-- Over every test, the section of x + x agrees with the section of 2x. -/
theorem positive :
    (zeroStructure base).SatisfiesLaw (Int.castRingHom _) (law 2) := by
  intro T g x
  apply (modulePointTopEquiv ((zeroStructure base).carrier .state) g).injective
  simp only [law, CarrierArithmetic.value, SheafPolynomialStructure.arithmetic_add,
    SheafPolynomialStructure.arithmetic_scale, map_ofNat, two_smul]

/-- Definition 6.1 sheaf test. Injectivity of the section equivalence preserves the nonzero witness
needed to refute the equation identifying doubling with identity. -/
theorem unit_ne :
    modulePointTopEquiv (unitModule base) (𝟙 base) unitPoint ≠ 0 := by
  intro h
  apply unitPoint_ne_zero
  apply (modulePointTopEquiv (unitModule base) (𝟙 base)).injective
  rw [h, modulePointTopEquiv_apply]
  rfl

/-- The law x + x = x would force the unit point to vanish. -/
theorem negative :
    ¬ (zeroStructure base).SatisfiesLaw (Int.castRingHom _) (law 1) := by
  intro h
  have e := congrArg (modulePointTopEquiv ((zeroStructure base).carrier .state) (𝟙 base))
    (h base (𝟙 base) (Assignment.cons unitPoint Assignment.empty))
  simp only [law, CarrierArithmetic.value, SheafPolynomialStructure.arithmetic_add,
    SheafPolynomialStructure.arithmetic_scale, map_one, one_smul] at e
  exact unit_ne (add_left_cancel (e.trans (add_zero _).symm))

end SHIGURE.PolynomialRealizations.ArithmeticSheafExample
