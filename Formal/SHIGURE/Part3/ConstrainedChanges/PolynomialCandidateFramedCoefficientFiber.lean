import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuotedChange
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedEvaluationStrong

/-! # Transport local expressions over the actual coefficient base

## Implementation notes

Apply the previously constructed matrix action. The target
quotation uses the given affine refinement and reconstructed
inverse variables. No chart is chosen by essential surjectivity.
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

/-- Theorem 8.6. The fiber of actual expressions and comparison
words at the prescribed section data. -/
def framedSyntaxCat (a : CoefficientBase P) :=
  Cat.of (FramedSyntax J a.2)

/-- Theorem 8.6. Evaluation in each fiber is the equivalence
with its own coefficient arrays. -/
def framedFiberEquivalence (a : CoefficientBase P) :
    framedSyntaxCat J a ≌ (coefficientMatrixFamily J).obj ⟨a⟩ :=
  letI := recordedMatrixGroupoid J a.2
  framedNormalEquivalence J a.2

/-- Theorem 8.6. Quote the prescribed local words on these arrays. -/
def framedFiberQuote (a : CoefficientBase P) :
    (coefficientMatrixFamily J).obj ⟨a⟩ ⥤ framedSyntaxCat J a :=
  letI := recordedMatrixGroupoid J a.2
  framedRestoration J a.2

/-- Theorem 8.6. The comparison to the input matrices uses the
actual entry equalities in the prescribed charts. -/
def framedFiberQuoteIso (a : CoefficientBase P) :
    framedFiberQuote J a ⋙ (framedFiberEquivalence J a).functor ≅ 𝟭 _ :=
  letI := recordedMatrixGroupoid J a.2
  framedRestorationIso J a.2

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
