import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedCoefficientAction
import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily

/-! # Pseudonatural evaluation of the generated syntax

## Implementation notes

Compose the two real evaluation squares before aligning
universes. The comparison with independent diagrams retains
the chosen chart refinements over the coefficient base.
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

/-- Theorem 8.6. The syntax family with its specified actions. -/
def framedSyntaxFamily := (framedCoefficientTransport J).family

/-- Theorem 8.6. Evaluation commutes with every base arrow,
with unit and composition coherence in the original universes. -/
def framedSyntaxEvaluation :
    FamilyComparison (framedSyntaxFamily J) (coefficientLocusFamily J) :=
  (framedCoefficientTransport J).comparison.comp (coefficientEvaluation J)

/-- Theorem 8.6. Each component of this comparison is the
equivalence of the generated syntax with the independent locus. -/
theorem framedSyntaxEvaluation_equivalence (a : CoefficientBase P) :
    ((framedSyntaxEvaluation J).app a).IsEquivalence := by
  letI := coefficientEvaluation_isEquivalence J a
  exact inferInstanceAs ((framedFiberEquivalence J a).functor ⋙
    (coefficientEvaluation J).app a).IsEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
