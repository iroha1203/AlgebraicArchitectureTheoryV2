import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinWholeExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonParameterPinIndexed

/-! # The retained parameter of the original quadratic identity comparison -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples.OriginalParameterWholeFixture

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

/-- The same original quadratic datum on the actual two-member cover. -/
abbrev D := originalPairwise
/-- The original retained parameter name of the quadratic specification. -/
abbrev parameter : quadraticSpec.Parameter := ()
/-- The vertex at which the original parameter is defined. -/
abbrev vertex := quadraticSpec.parameterVertex parameter
/-- The sort at which the retained parameter takes values. -/
abbrev sort := quadraticSpec.parameterSort parameter
/-- The common original shape for comparing the quadratic diagram to itself. -/
abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
/-- Alignment for the identity test of Theorem 8.6. The shape equality supplies the quiver map used
to read the quadratic parameter at corresponding vertices. -/
abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape

/-- The original identity interpretation at each vertex. -/
abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
/-- The actual identity theory comparison at each vertex. -/
abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z :=
  Iso.refl _
/-- The chosen interpretation represents that same identity theory comparison. -/
theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _

/-- The original name's position after applying its theory comparison. -/
abbrev position := comparedParameterPosition (P := quadraticSpec) (Q := quadraticSpec)
  parameter (ρ.obj vertex) (a vertex)
/-- The original name is unchanged by the identity comparison. -/
theorem position_eq : position = parameterPosition quadraticSpec parameter := rfl

/-- The already constructed original quadratic whole comparison. -/
noncomputable abbrev W := originalQuadraticIdentityComparison

/-- The actual endpoint read from that whole comparison. -/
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
