import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestSolutionTransport

/-! # The equivalence at each algebra

## Implementation notes

Identify the component with the comparison of the two
successive pullbacks using the original chart evaluation.
-/

universe u s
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
    (side : EndpointChoice) (a : ModelGroupoid ((testModels A).obj ⟨CommAlgCat.of R R⟩))

local notation "models" => modelComparisonFamily (testModels A)
local notation "fixed" => coefficientRealizationPoint models a
local notation "records" => testLocus J A
local notation "read" => testChange J A edge

variable (E : CommAlgCat.{u} R ⥤ Type s) (V : Subfunctor E)
  (ev : FamilyComparison (locusEndpointFamily J A edge side a) (discreteValueFamily E))

attribute [local instance] testLocus_isGroupoid

local notation "words" => (fun X => FramedSyntax J (Sigma.snd (A.obj X)))
local notation "endpt" => FamilyComparison.comp read (EndpointChoice.family (testModels A) side)
local notation "solutions" => locusSolutions J A edge side a E V ev
local notation "syn" => testSolutionFamily J A edge side a E V ev
local notation "readSol" => testSolutionEvaluation J A edge side a E V ev

/-- Corollary 8.9. The coherent comparison evaluates by an
equivalence of the complete conditional groupoids. -/
theorem testSolution_isEquivalence (X : CommAlgCat.{u} R) :
    ((readSol).app X).IsEquivalence :=
  inferInstanceAs (presentSolutions records (testModels A) endpt fixed E V ev words
    (testWords J A) X).functor.IsEquivalence

/-- Corollary 8.9. At every algebra use the same conditional
presentation, with the original functor on objects and arrows. -/
def testSolutionEquivalence (X : CommAlgCat.{u} R) :
    (syn).obj ⟨X⟩ ≌ (solutions).obj ⟨X⟩ :=
  letI := testSolution_isEquivalence J A edge side a E V ev X
  ((readSol).app X).asEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
