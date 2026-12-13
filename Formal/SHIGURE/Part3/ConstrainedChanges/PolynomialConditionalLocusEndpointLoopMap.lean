import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusChangeRead
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDetectSolutionLoop

/-! # Preservation of endpoint identities on the coefficient locus

## Implementation notes

Apply the change comparison of Construction 8.8 to the original
coefficient arrow before restricting to algebra tests.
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

/-- The fixed-end condition is preserved by every change of the
declared coefficients in Corollary 8.9. -/
theorem locusEndpointLoop_map {X Y : CoefficientBase P} (f : X ⟶ Y)
    (edge : S.Edge) (side : EndpointChoice) :
    letI := independentLawfulGroupoid J X.1.unop
    letI := independentLawfulGroupoid J Y.1.unop
    ∀ {x : (markedAtlasLocus J X.2).FullSubcategory} (m : x ⟶ x),
      (readLocusChange J edge X.2 ⋙ side.functor _).map m = 𝟙 _ →
      (readLocusChange J edge Y.2 ⋙ side.functor _).map
        ((coefficientBaseLocus J f).map m) = 𝟙 _ := by
  letI := independentLawfulGroupoid J X.1.unop
  letI := independentLawfulGroupoid J Y.1.unop
  intro x m h
  let M := declaredModelFamily P
  let F := (locusChangeFamily J edge).comp (side.family M)
  let B := ((modelComparisonFamily M).map f.toLoc).toFunctor
  exact endpointLoop_map ((coefficientLocusFamily J).map f.toLoc).toFunctor B
    (F.app X) (F.app Y) (F.naturality f) (x := x) m h

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
