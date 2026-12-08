import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterWholeIdentityExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeParameterExtra

/-! # The actual quadratic comparison with its retained parameter and extras -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

open OriginalParameterWholeFixture

private abbrev two : localCover.I₀ := (0 : Fin 2)

private theorem q (e : quadraticSpec.shape.Edge) :
    Theory.ofInterpretation (quadraticSpec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (quadraticSpec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rcases e with ⟨x, y, f⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private abbrev ranks : ∀ z s, quadraticSpec.rank (ρ.obj z) ((a z).onSort s) = quadraticSpec.rank z s :=
  fun _ _ => rfl

private noncomputable abbrev localEndpoint (r : localCover.I₀) :=
  D.chartVertexEndpoint D r vertex (ρ.obj vertex) (a vertex) (ranks vertex)
    (D.originalWholeChartGL D sameShape a α ha W ranks vertex r)

/-- The actual whole quadratic comparison preserves the nonzero retained
parameter, gives its same original GL condition on the cover, and recovers
the original extra equation, unit and inverse on the D(6) test of D(2). -/
theorem originalQuadraticWholeParameter_preserves :
    (∀ r : localCover.I₀,
      D.parameter parameter r ≫ ((localEndpoint r).onSort sort).hom =
        D.originalParameterNamedLocalTarget parameter position position_eq r) ∧
      D.affineTestExtraConditions two overlapToTwo := by
  have recovered := D.originalWholeParameter_and_affineExtra D sameShape a α ha q W ranks
    parameter parameter two overlapToTwo position_eq
  exact ⟨recovered.1.mp actualParameterPin, recovered.2.1⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
