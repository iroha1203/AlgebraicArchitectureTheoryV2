import Formal.SHIGURE.Part1.TheorySortMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeComparisonTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisRankTwoExamples

/-! # Original merged sorts and noncommuting bases in the actual polynomial mode

Only the existing nonlinear models, collapse and rank-two moving comparison
are used. The total objects package those independent models unchanged.
The GL tests use the same actual natural-model category and its native evaluation.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.FramedModeOriginalExamples

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.SemanticChanges

namespace MergedSort

open ActualModelExamples SheafPolynomialQuadraticExamples SheafInterpretationExamples

/-- The original interpreted locally free model, unchanged, is an object of
its actual theory row. No degree bound or reconstructed model is supplied. -/
def source : TotalCategory
    ((LocallyFreePolynomialModels.schemeRows.row (op base)).toPseudoFunctor') :=
  ⟨⟨mergedTheory, inferInstance, inferInstance⟩, mergedPulled⟩

/-- The existing noninvertible interpreted collapse is a whole actual mode
Hom to the original bounded quadratic object, with the original quotient base. -/
def collapse : source ⟶ boundedModeObject quadraticModel :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation mergedInterpretation), mergedCollapse⟩

/-- The total object has precisely the original independent interpreted model. -/
theorem source_model : source.fiber = mergedPulled := rfl

/-- The total arrow keeps the original many-sort interpretation as its base. -/
theorem collapse_base : collapse.base.hom = Theory.ofInterpretation mergedInterpretation := rfl

/-- Its actual quotient base still merges state and value; this is not an identity sort map. -/
theorem collapse_base_not_injective :
    ¬ Function.Injective (Theory.sortMap collapse.base.hom) := by
  change ¬ Function.Injective mergedInterpretation.onSort
  exact mergedInterpretation_not_injective

/-- Both the noninvertible state and the retained parameter are the original
whole sheaf maps, rather than newly chosen functions on one test algebra. -/
theorem collapse_components :
    collapse.fiber.onSort SortName.state = (0 : line ⟶ line) ∧
      collapse.fiber.onSort SortName.parameter = 𝟙 line :=
  ⟨mergedCollapse_components.2, mergedCollapse_components.1⟩

/-- Every actual scheme-valued test reads the same entire original native Hom. -/
theorem collapse_native (Y : Scheme) (g : Y ⟶ base) :
    collapse.fiber.toNativeModelHom Y g =
      (LocallyFreePolynomialModels.evaluate Y g).map mergedCollapse := rfl

/-- Native evaluation retains the original failure of state injectivity;
the reused quadratic collapse provides its actual nonzero-point witness. -/
theorem collapse_native_not_injective :
    ¬ Function.Injective
      (((LocallyFreePolynomialModels.evaluate base (𝟙 base)).map collapse.fiber).hom.onSort
        SortName.state) := by
  have same :
      (collapse.fiber.toNativeModelHom base (𝟙 base)).hom.onSort SortName.state =
        (SheafInterpretationExamples.collapse.toNativeModelHom base (𝟙 base)).hom.onSort
          SortName.state := by
    funext x
    rfl
  intro injective
  exact SheafInterpretationExamples.collapse_not_injective (same ▸ injective)

end MergedSort

namespace RankTwo

open MovingBasisRankTwoExamples PolynomialBasisMatrixExamples

/-- The original rank-two vocabulary has its existing empty relation sort. -/
local instance rankTwoRelEmpty : IsEmpty (equationTheory equations).signature.Rel :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The same original rank-two vocabulary has no partial primitives. -/
local instance rankTwoPartialEmpty : IsEmpty (equationTheory equations).signature.Partial :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Use the existing natural-model category dictionary at this concrete
original equation theory, without asking class search to invert equationTheory. -/
local instance rankTwoModeCategory :
    Category.{1,1} (NaturalModels ℤ (equationTheory equations)) :=
  @NaturalModels.instCategory ℤ inferInstance (equationTheory equations)
    rankTwoRelEmpty rankTwoPartialEmpty

/-- The original independent upper and lower bases satisfy the whole actual
natural-model comparison square, including every coefficient algebra. -/
theorem correct_mode_square :
    correctComparison.sourceIso.toModeIso.hom ≫
        naturalChangeHomEquiv (Interpretation.identity (equationTheory equations))
          ((point 1).changeBasis (bases upper lower)).source
          ((point 1).changeBasis (bases upper lower)).target
          ((point 1).changeBasis (bases upper lower)).change.val =
      naturalChangeHomEquiv (Interpretation.identity (equationTheory equations))
          (point 1).source (point 1).target (point 1).change.val ≫
        (interpretationPullbackFunctor (Interpretation.identity (equationTheory equations))).map
          correctComparison.targetIso.toModeIso.hom :=
  NaturalLinearComparison.mode_square correctComparison

/-- Native evaluation of the source mode iso recovers the whole original
upper-basis model iso, including its inverse, on every coefficient algebra. -/
theorem source_mode_native (K : Type) [CommRing K] [Algebra ℤ K] :
    (NaturalModels.evaluate K).mapIso correctComparison.sourceIso.toModeIso =
      correctComparison.sourceIso.modelIso K :=
  NaturalLinearModelIso.toModeIso_evaluate correctComparison.sourceIso K

/-- The independent lower-basis mode iso has the same whole native recovery. -/
theorem target_mode_native (K : Type) [CommRing K] [Algebra ℤ K] :
    (NaturalModels.evaluate K).mapIso correctComparison.targetIso.toModeIso =
      correctComparison.targetIso.modelIso K :=
  NaturalLinearModelIso.toModeIso_evaluate correctComparison.targetIso K

/-- The wrong lower-times-upper state is rejected at the original native e₀
and output coordinate one after both actual mode endpoints are evaluated. -/
theorem wrong_order_mode_state :
    (naturalChangeHomEquiv (Interpretation.identity (equationTheory equations))
        (point (lower * upper)).source (point (lower * upper)).target
        (point (lower * upper)).change.val).val.app ℤ ()
      (((NaturalModels.evaluate ℤ).mapIso correctComparison.sourceIso.toModeIso).hom.hom.onSort
        () (![1, 0] : Fin 2 → ℤ)) (1 : Fin 2) ≠
      ((NaturalModels.evaluate ℤ).mapIso correctComparison.targetIso.toModeIso).hom.hom.onSort ()
        ((naturalChangeHomEquiv (Interpretation.identity (equationTheory equations))
          (point 1).source (point 1).target (point 1).change.val).val.app ℤ () (![1, 0] : Fin 2 → ℤ)) (1 : Fin 2) := by
  rw [NaturalLinearModelIso.toModeIso_evaluate, NaturalLinearModelIso.toModeIso_evaluate]
  simp only [NaturalLinearModelIso.modelIso_hom_apply]
  change (point (lower * upper)).change.val.val.app ℤ ()
      ((PolynomialBasisFamily.natural ((family upper)⁻¹)).app ℤ () (![1, 0] : Fin 2 → ℤ)) (1 : Fin 2) ≠
    (PolynomialBasisFamily.natural ((family lower)⁻¹)).app ℤ ()
      ((point 1).change.val.val.app ℤ () (![1, 0] : Fin 2 → ℤ)) (1 : Fin 2)
  exact wrong_actual_square_at_e0

end RankTwo
end SHIGURE.PolynomialRealizations.FramedModeOriginalExamples
