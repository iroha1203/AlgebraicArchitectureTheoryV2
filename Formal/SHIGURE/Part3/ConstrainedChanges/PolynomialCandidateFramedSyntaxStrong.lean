import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAlignedEquivalence

/-! # The strong transformation on the actual syntax family

## Implementation notes

The free comparison words and semantic comparisons can live in
different universes. Read the lifted components back along the
canonical equivalences to recover the original functors.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same)

/-- Theorem 8.6. Coherent evaluation as a strong transformation
on the universe-aligned families. -/
def framedSyntaxStrong :=
  (framedSyntaxEvaluation J).asSmallStrong

/-- Theorem 8.6. Reading back a component gives exactly the
original evaluation on all objects and all comparisons. -/
theorem framedSyntaxStrong_component (a : CoefficientBase P) :
    AsSmall.up ⋙ ((framedSyntaxStrong J).app ⟨a⟩).toFunctor ⋙ AsSmall.down =
      (framedSyntaxEvaluation J).app a :=
  (framedSyntaxEvaluation J).asSmallStrong_component a

/-- Theorem 8.6. The lifted evaluation has equivalences for
all components, including after nonflat coefficient changes. -/
theorem framedSyntaxStrong_equivalence (a : CoefficientBase P) :
    ((framedSyntaxStrong J).app ⟨a⟩).toFunctor.IsEquivalence :=
  alignedEvaluationEquivalence (framedSyntaxEvaluation J) a (framedSyntaxEvaluation_equivalence J a)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
