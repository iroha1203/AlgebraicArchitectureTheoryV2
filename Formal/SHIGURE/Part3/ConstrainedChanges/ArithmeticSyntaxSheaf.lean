import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticMatrixSheaf
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxFamily

/-! # Evaluation of the actual framed expressions on the arithmetic locus

## Implementation notes

Compose the evaluation of Theorem 8.6 with the explicit reading of
the same independent marked object. An abstract equivalence chosen
separately for each fiber would not identify the maps of coefficients.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "D" => fun i => labels (L i) (d i)
local notation "G" => independentMarkedGroupoid J (fun i (x : {A : IndependentMarkedDiagram (P i) T // IndependentMarkedDiagram.OriginalRelations A}) => x)
local notation "H" => independentMarkedGroupoid (index L J) (fun i (x : {A : IndependentMarkedDiagram (compile (L i)) T // IndependentMarkedDiagram.OriginalRelations A}) => x)

/-- The full syntax including comparison words presents the sheaf locus
of Definition 8.5 across all original translation indices. -/
def syntaxSheafEquivalence :
    letI := G
    FramedSyntax (index L J) D ≌ (sheafLocus L J d).FullSubcategory := by
  letI := G
  letI := H
  exact (framedSyntaxEquivalence (index L J) D).trans (markedSheafEquivalence L J d)

/-- Every framed syntax object and comparison uses the very same
normal-form matrix evaluation as the independent matrix equivalence. -/
theorem syntaxSheaf_normal :
    letI := G
    letI := recordedMatrixGroupoid (index L J) D
    (syntaxSheafEquivalence L J d).functor =
      framedNormalForm (index L J) D ⋙ (matrixSheafEquivalence L J d).functor := by
  letI := G
  letI := recordedMatrixGroupoid (index L J) D
  rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
