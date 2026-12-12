import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCandidateEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayLocus

/-! # Extracting a single marked candidate on the chosen charts

## Implementation notes

Keep the whole local presentation when extracting the candidate of
Theorem 8.6. The original marks give the transition laws, and validity
on the chosen tests supplies the separate inverse entries.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}

namespace IndependentMarkedDiagram

variable (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- The extraction step of Theorem 8.6 needs just the original lawful
diagram and its frames of Definition 8.5, prior to any additional tests. -/
def extractMarkedCandidate : MarkedAffineCandidate P T where
  U := U
  D := A.originalExplicitAtlas law U tests
  overlap := A.originalExplicitAtlas_overlap law U tests
  arrays := A.originalFixedArrays law U tests
  fixed := A.originalFixedArrays_compatible law U tests
  common := A.originalArrays_sharedCompatible law U tests
  sections := A.originalColumns_compatible law U tests

/-- For the object comparison of Theorem 8.6, the candidate uses
exactly the earlier array evaluation on the chosen charts. -/
theorem extractMarkedCandidate_evaluate :
    (A.extractMarkedCandidate law U tests).evaluate =
      ⟨A.evaluateOriginalArrays law U tests, A.evaluateOriginalArrays_relations law U tests⟩ := rfl

/-- Under the prescribed conditions of Definition 8.5 the inverse
variables of Theorem 8.6 live on the same extracted candidate. -/
def extractMarkedRecords (decl : OriginalExtraCoordinates P T)
    (valid : ∀ r, A.HasOriginalExtrasOn decl (tests r)) :
    (A.extractMarkedCandidate law U tests).Records decl :=
  A.originalPrescribedRecords law U tests decl valid

end IndependentMarkedDiagram
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
