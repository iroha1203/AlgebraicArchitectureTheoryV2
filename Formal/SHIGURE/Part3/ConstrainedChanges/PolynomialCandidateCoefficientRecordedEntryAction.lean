import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientFrameAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexMapFrame

/-! # The image of a recorded GL on a coefficient test

## Implementation notes

Use the original matrix in its specified frames. On the new
atlas evaluate the arrow actually reconstructed by fullness.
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

variable (X Y : Σ i, RecordedCandidate decl i)
local notation "Xf" => coefficientRecordedFamily f decl X
local notation "Yf" => coefficientRecordedFamily f decl Y

open PolynomialCandidateNativePins

variable (a : RecordedMatrixHom J decl X Y)
    (z : (P X.1).shape.Vertex) (r : (X.2.1.comparisonCover Y.2.1).I₀)
    (s : ((P X.1).signature z).SortType)

local notation "R" => MarkedAffineCandidate.comparisonCover
    (Sigma.fst (Sigma.snd X)) (Sigma.fst (Sigma.snd Y))
local notation "v" => vertexOfEq (same (Sigma.fst X)) z

variable {Z : Scheme.{u}} (q : Z ⟶ (X.2.1.comparisonCover Y.2.1).X r) (g : Z ⟶ U.left)
    (h : g ≫ f.left = q ≫ (X.2.1.comparisonCover Y.2.1).f r)

/-- Theorem 8.6 takes the original matrix on a pairwise chart
to its entrywise image on every compatible test of the new base. -/
theorem coefficientRecordedEntry_action :
    let L := Marked.freeModuleSheaf Z ((P X.1).rank z s)
    let b := coefficientRecordedArrow J f decl X Y a
    map L ((nativePolynomialPullback g).map (recordedVertexMap J pulled v Xf Yf b))
        (coefficientFrame J f decl v X ((R).f r) q g h (recordedSource J decl X Y z r s)) =
      frameAction
        (coefficientFrame J f decl v Y ((R).f r) q g h (recordedTarget J decl X Y a z r s))
        (Matrix.GeneralLinearGroup.map q.appTop.hom (recordedEntry J decl X Y a z r s)) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact coefficientFrame_action J f decl v X Y ((R).f r) q g h a
    (recordedSource J decl X Y z r s) (recordedTarget J decl X Y a z r s)
    (recordedEntry J decl X Y a z r s) (recordedVertexMap_frame J decl X Y a z r s)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
