import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestWords

/-! # Changing the coefficients of the solution words

## Implementation notes

Use the action on the specified pulled charts before taking
the two fibers. Reuse its entire naturality square.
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

variable {R : Type u} [CommRing R] (A : CommAlgCat.{u} R ⥤ CoefficientBase P)

variable {X Y : CommAlgCat.{u} R} (f : X ⟶ Y)

/-- The prescribed action on the original words of Theorem 8.6. -/
def testWordsMap : FramedSyntax J (A.obj X).2 ⥤ FramedSyntax J (A.obj Y).2 :=
  ((framedSyntaxFamily J).map (A.map f).toLoc).toFunctor

/-- The comparison of Theorem 8.6 before fixing an endpoint
in Corollary 8.9, on every actual algebra arrow. -/
def testWordsSquare :
    testWordsMap J A f ⋙ (testWords J A Y).functor ≅
      (testWords J A X).functor ⋙ ((testLocus J A).map f.toLoc).toFunctor :=
  (framedSyntaxEvaluation J).naturality (A.map f)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
