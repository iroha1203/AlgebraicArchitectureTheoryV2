import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusStrictEvaluation

/-! # Recovering the original records of strict solutions

## Implementation notes

Read the strict comparison at each algebra as the two-stage
equivalence. The underlying record in the inverse is unchanged.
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
local notation "sol" => locusSolutions J A edge side a E V ev
local notation "strictSol" => locusStrictSolutions J A edge side a E V ev
local notation "forward" => locusStrictEvaluation J A edge side a E V ev
local notation "back" => locusStrictRestoration J A edge side a E V ev

variable (X : CommAlgCat.{u} R)

/-- Corollary 8.9. Both components come from the same
equivalence on the actual fibers of (8.1). -/
def locusStrictComponents :
    {e : (strictSol).obj ⟨X⟩ ≌ (sol).obj ⟨X⟩ //
      e.functor = (forward).app X ∧ e.inverse = (back).app X} :=
  ⟨strictConditionalRecordEquivalence records read side fixed E V ev X, rfl, rfl⟩

/-- Construction 8.8. Restoration retains the original marked
diagram, including the translation index and its fixed names. -/
theorem locusStrict_record (x : (sol).obj ⟨X⟩) :
    (((back).app X).obj x).fst.obj.fst.fst = x.fst.fst :=
  strictConditionalRestoration_record records read side fixed E V ev X x

/-- The value in the specified subfunctor in (8.1) is the
original witness, even for evaluations depending on the identification. -/
theorem locusStrict_value (x : (sol).obj ⟨X⟩) :
    (((back).app X).obj x).snd = x.snd := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
