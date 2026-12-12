import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFullTransportAction

/-! # Reading the syntax action before specializing the arrow

## Implementation notes

Keep the two coefficient objects distinct until after
identifying the specified action on matrix arrays.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same)

/-- Theorem 8.6. Over every arrow of the coefficient base,
the chosen quotation follows the actual matrix functor. -/
theorem framedSyntax_action {a b : CoefficientBase P} (g : a ⟶ b) :
    ((framedSyntaxFamily J).map g.toLoc).toFunctor =
      framedCoefficientAction J g :=
  fullTransport_map (coefficientMatrixFamily J) (framedSyntaxCat J)
    (fun a => (framedFiberEquivalence J a).functor)
    (fun a => (framedFiberEquivalence J a).fullyFaithfulFunctor)
    (fun f => framedCoefficientAction J f) (fun f => framedCoefficientSquare J f) g

/-- Theorem 8.6. Separate the quotation from the chart pullback. -/
theorem framedCoefficientAction_eq {a b : CoefficientBase P} (g : a ⟶ b) :
    framedCoefficientAction J g =
      ((framedFiberEquivalence J a).functor ⋙
        ((coefficientMatrixFamily J).map g.toLoc).toFunctor) ⋙ framedFiberQuote J b := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
