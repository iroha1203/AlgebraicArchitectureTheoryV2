import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexReadout

/-! # Reading a vertex after restriction

## Implementation notes

Read the vertex before changing the test scheme. Only the
original recorded comparison enters this formula.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "M" => recordedMatrixGroupoid J decl

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)

/-- The test functor of Theorem 8.6 pulls the vertex map of the
original matrix comparison along its given structural map. -/
theorem recordedAt_vertexMap {W : Scheme.{u}} (p : W ⟶ T.left) (a : RecordedMatrixHom J decl X Y) :
    letI := M
    (recordedAt J decl p v).map (show X ⟶ Y from a) =
      (nativePolynomialPullback p).map (recordedVertexMap J decl v X Y a) := by
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
