import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusEndpointLoopMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestChange

/-! # Preserving the endpoint equation at an algebra test

## Implementation notes

Use the original record and its comparison at the given test.
The output is expressed using the actual family of algebra tests.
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
    (side : EndpointChoice)

local notation "endpt" => FamilyComparison.comp (testChange J A edge)
  (EndpointChoice.family (testModels A) side)

/-- Corollary 8.9. An original loop fixing the chosen endpoint
has the same property after passage to the test algebra. -/
theorem testEndpointLoop_map {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T) (Y : CommAlgCat.{u} R)
    (f : (coefficientDeclarations P).elementsMk (Opposite.op T) decl ⟶ A.obj Y) :
    letI := independentLawfulGroupoid J T
    ∀ {x : (markedAtlasLocus J decl).FullSubcategory} (m : x ⟶ x),
      (readLocusChange J edge decl ⋙ side.functor _).map m = 𝟙 _ →
      ((endpt).app Y).map ((coefficientBaseLocus J f).map m) = 𝟙 _ := by
  letI := independentLawfulGroupoid J T
  intro x m h
  exact locusEndpointLoop_map J f edge side (x := x) m h

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
