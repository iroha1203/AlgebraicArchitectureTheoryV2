import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusChangeRead

/-! # The admitted change over the coefficient algebras

## Implementation notes

Reindex the existing independent family, including its units
and composition comparisons. This allows the same comparison to
be used with any specification of the ground morphism.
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
    (edge : S.Edge)

/-- Construction 8.8. The original models over the test algebras. -/
def testModels := A.toPseudoFunctor.comp (declaredModelFamily P)

/-- Construction 8.8. All admitted records and their marked arrows. -/
def testLocus := A.toPseudoFunctor.comp (coefficientLocusFamily J)

/-- Corollary 8.9. Read the selected original change as a
pseudonatural comparison over all test algebra homomorphisms. -/
def testChange : FamilyComparison (testLocus J A) (changeFamily (testModels A)) :=
  (FamilyComparison.baseReindex A (locusChangeFamily J edge)).comp
    (reindexChanges (declaredModelFamily P) A)

/-- Construction 8.8. The selected edge component on all
record comparisons at the actual test. -/
theorem testChange_app (Y : CommAlgCat.{u} R) :
    letI := independentLawfulGroupoid J (A.obj Y).1.unop
    (testChange J A edge).app Y = readLocusChange J edge (A.obj Y).2 := by
  letI := independentLawfulGroupoid J (A.obj Y).1.unop
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
