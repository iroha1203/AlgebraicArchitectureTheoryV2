import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedAtVertexMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedIndexedFrame

/-! # Reading the original comparison before transport

## Implementation notes

Take the given matrix equation at the common vertex using
the whole original arrow prior to test restriction.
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

variable (X Y : Σ i, RecordedCandidate decl i)

open PolynomialCandidateNativePins

variable (a : RecordedMatrixHom J decl X Y)
    (z : (P X.1).shape.Vertex) (r : (X.2.1.comparisonCover Y.2.1).I₀)
    (s : ((P X.1).signature z).SortType)

local notation "R" => MarkedAffineCandidate.comparisonCover
    (Sigma.fst (Sigma.snd X)) (Sigma.fst (Sigma.snd Y))
local notation "v" => vertexOfEq (same (Sigma.fst X)) z

/-- The exact GL in Theorem 8.6 is read in the original recorded
frames after restriction of the entire vertex comparison. -/
theorem recordedVertexMap_frame :
    map (Marked.freeModuleSheaf ((R).X r) ((P X.1).rank z s))
      ((nativePolynomialPullback ((R).f r)).map (recordedVertexMap J decl v X Y a))
      (recordedSource J decl X Y z r s) =
      frameAction (recordedTarget J decl X Y a z r s) (recordedEntry J decl X Y a z r s) := by
  letI := M
  let L := Marked.freeModuleSheaf ((R).X r) ((P X.1).rank z s)
  have e := recordedAt_vertexMap J decl v X Y ((R).f r) a
  exact (congrArg (fun m => map L m (recordedSource J decl X Y z r s)) e.symm).trans
    (recordedAt_frame J decl X Y a z r s)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
