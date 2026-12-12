import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateWrongSignGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTranslatedResiduals

/-! # Primitive rejection on the genuine overlap

## Implementation notes

The quantity test at the rational point over D(6) rules out
the signed primitive comparison. Transport this obstruction
through the same coefficient test as in the full Hom.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames

open PolynomialCandidateRefinedEndpointGL MvPolynomial

local notation "L" => overlapUnframed
local notation "i₀" => Interpretation.identity theory
local notation "rank₀" => fun _ : signature.SortType => 1

/-- Theorem 8.6. The invertible signed family on D(6) cannot
satisfy both sets of primitive coefficient equations. -/
theorem wrongSignGL_fails :
    letI : IsAffine overlapScheme := by unfold overlapScheme; infer_instance
    let N := (L).toChartNaturalModel (spec.degree ()) residualFrame
    let M := translatedMatrices (i₀).onSort (n := rank₀) (fun _ => rfl) wrongSignGL
    ¬ ((∀ f j ν, coeff ν (totalLinearResidual i₀ N N M f j) = 0) ∧
      (∀ q j ν, coeff ν (quantityLinearResidual i₀ N N M q j) = 0)) := by
  letI : IsAffine overlapScheme := by unfold overlapScheme; infer_instance
  intro N M h
  have p := (translated_preserves_iff (S := theory) (U := theory)
    (m := rank₀) (n := rank₀) (spec.degree ()) (spec.degree ()) L L
    residualFrame residualFrame i₀ (fun _ => rfl) wrongSignGL).mpr h
  exact badCoefficient_not_preserves ((funext wrongSignGL_map) ▸ p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
