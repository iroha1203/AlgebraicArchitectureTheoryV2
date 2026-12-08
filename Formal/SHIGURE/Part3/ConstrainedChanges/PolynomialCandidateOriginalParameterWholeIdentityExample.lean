import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinWholeExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonParameterPinIndexed

/-! # The retained parameter of the original quadratic identity comparison -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples.OriginalParameterWholeFixture

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

abbrev D := originalPairwise
abbrev parameter : quadraticSpec.Parameter := ()
abbrev vertex := quadraticSpec.parameterVertex parameter
abbrev sort := quadraticSpec.parameterSort parameter
abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape

abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z :=
  Iso.refl _
theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _

abbrev position := comparedParameterPosition (P := quadraticSpec) (Q := quadraticSpec)
  parameter (ρ.obj vertex) (a vertex)
theorem position_eq : position = parameterPosition quadraticSpec parameter := rfl

noncomputable abbrev W := originalQuadraticIdentityComparison

noncomputable abbrev wholeEndpoint :=
  D.originalWholeEndpoint D sameShape a α ha W vertex

/-- The original quadratic whole comparison fixes its retained parameter. -/
theorem actualParameterPin :
    D.originalDescendedParameter parameter ≫ (wholeEndpoint.onSort sort).hom =
      D.originalParameterNamedTarget parameter position position_eq := by
  calc
    _ = D.originalDescendedParameter parameter := by
      let H := D.originalDescendedParameter parameter
      have read : (wholeEndpoint.onSort sort).hom =
          𝟙 ((D.globalModel vertex).str.carrier sort) :=
        originalQuadraticIdentityComparison_onSort vertex sort
      exact (congrArg (fun g => H ≫ g) read).trans (Category.comp_id H)
    _ = _ := by
      change D.originalDescendedParameter parameter = D.originalDescendedParameter parameter ≫ 𝟙 _
      exact (Category.comp_id _).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples.OriginalParameterWholeFixture
