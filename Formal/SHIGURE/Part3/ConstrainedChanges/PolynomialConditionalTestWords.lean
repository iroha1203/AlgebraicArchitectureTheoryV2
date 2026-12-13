import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestChange
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxFamily

/-! # The prescribed syntax comparison over each algebra

## Implementation notes

Evaluate the actual words and reindex the action at the given
arrow of the coefficient base. Every component is the original
normalization followed by recorded evaluation.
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

/-- Corollary 8.9. The input equivalence of Theorem 8.6 is the
one already constructed on the full coefficient family. -/
def testWords (X : CommAlgCat.{u} R) :
    FramedSyntax J (A.obj X).2 ≌ (testLocus J A).obj ⟨X⟩ := by
  letI := framedSyntaxEvaluation_equivalence J (A.obj X)
  exact ((framedSyntaxEvaluation J).app (A.obj X)).asEquivalence

/-- The evaluation used in Corollary 8.9 is the same functor on
all words as at the fixed independent locus of Theorem 8.6. -/
theorem testWords_read (X : CommAlgCat.{u} R) :
    letI := independentLawfulGroupoid J (A.obj X).1.unop
    (testWords J A X).functor = (framedSyntaxEquivalence J (A.obj X).2).functor := by
  letI := independentLawfulGroupoid J (A.obj X).1.unop
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
