import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheoryLaw
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTranslationExample

/-! # Testing permitted interpretations on a nonlinear polynomial family -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheoryExample

open CategoryTheory ArithmeticTheory NaturalInterpretationContextExamples ArithmeticTranslationExample

/-- The extra axiom specifies the scaling of the quantity at the input x+x. -/
def source (n : ℤ) : ArithmeticTheory ℤ where
  theory := ⟨presentation.theory, inferInstance, inferInstance⟩
  index := Unit
  law _ := ⟨[.state], .state, homogeneous n⟩

/-- The target equation is the same scaling requirement on the nested quantity. -/
def target : ArithmeticTheory ℤ where
  theory := (source 16).theory
  index := Unit
  law _ := ⟨[.state], .state, translateArithmeticLaw interpretation (homogeneous 16)⟩

/-- The genuine typed replacement defines an arrow by the syntactic Law test. -/
def iterate : source 16 ⟶ target :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation interpretation),
    permitted_of_listed (S := source 16) (T := target) interpretation (fun _ => ⟨(), rfl⟩)⟩

/-- The independent quadratic model satisfies the quartic target requirement. -/
def actual : (target.free (RingHom.id ℤ)).FullSubcategory :=
  ⟨⟨fun _ => 1, model⟩,
    fun _ => (model.satisfiesLaw_interpretation_iff interpretation _ _).mp quartic⟩

/-- Apply this permitted quotient arrow to the original target model. -/
theorem iterate_preserves :
    (source 16).free (RingHom.id ℤ)
      ((PolynomialTheory.modelPullback iterate.val).obj actual.obj) :=
  iterate.property.1 ℤ (RingHom.id ℤ) actual.obj actual.property

/-- Keeping the same target and substitution but using the old factor fails. -/
theorem wrong_source :
    ¬ Permitted (S := source 4) (T := target)
      (ObjectProperty.homMk (Theory.ofInterpretation interpretation)) := by
  intro h
  exact old_factor_fails (h.1 ℤ (RingHom.id ℤ) actual.obj actual.property ())

end SHIGURE.PolynomialRealizations.ArithmeticTheoryExample
