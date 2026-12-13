import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSolutionTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestWordsMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusStrictEvaluation

/-! # Pseudonatural recovery from the actual generated words

## Implementation notes

Apply the same fully faithful lifting used for Theorem 8.6.
The target is the independent family of conditional records and
the source uses the chart action of the syntax family.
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

/-- Corollary 8.9. The transport on the generated solutions uses
the action on words, with its square over the independent locus. -/
def testSolutionTransport :=
  solutionTransport records (testModels A) endpt fixed E V ev words
    (testWords J A) (fun f => testWordsMap J A f) (fun f => testWordsSquare J A f)

/-- The actual conditional syntax family of Corollary 8.9. -/
def testSolutionFamily :=
  (testSolutionTransport J A edge side a E V ev).family

/-- Corollary 8.9. Recovery into (8.1) commutes with the
specified changes, including identities and compositions. -/
def testSolutionEvaluation :
    FamilyComparison (testSolutionFamily J A edge side a E V ev) solutions :=
  (testSolutionTransport J A edge side a E V ev).comparison

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
