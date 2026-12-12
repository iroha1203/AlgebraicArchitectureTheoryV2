import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedLiftIso

/-! # Naturality on the recovered original vertices

## Implementation notes

Project the whole marked square to an execution object. Cancel the
bounded comparison only after projection to this same vertex.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J pulled

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)
local notation "Xf" => coefficientRecordedFamily f decl X
local notation "Yf" => coefficientRecordedFamily f decl Y

/-- The arrow recovered in Theorem 8.6 has the original coefficient
action at every vertex, without forgetting its translation. -/
theorem coefficientVertexIso_natural (a : RecordedMatrixHom J decl X Y) :
    letI := G
    letI := H
    letI := M
    letI := N
    recordedVertexMap J pulled v Xf Yf (coefficientRecordedArrow J f decl X Y a) ≫
        (recordedLiftIso J f decl v Y Yf (coefficientRecordedAtIndex J f decl Y).val.hom).hom =
      (recordedLiftIso J f decl v X Xf (coefficientRecordedAtIndex J f decl X).val.hom).hom ≫
        (nativePolynomialPullback f.left).map (recordedVertexMap J decl v X Y a) := by
  letI := G
  letI := H
  letI := M
  letI := N
  let b : Xf ⟶ Yf := coefficientRecordedArrow J f decl X Y a
  exact recordedLiftIso_square J f decl v X Y Xf Yf a b
    (coefficientRecordedAtIndex J f decl X).val.hom (coefficientRecordedAtIndex J f decl Y).val.hom
    (coefficientRecordedArrow_square J f decl X Y a)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
