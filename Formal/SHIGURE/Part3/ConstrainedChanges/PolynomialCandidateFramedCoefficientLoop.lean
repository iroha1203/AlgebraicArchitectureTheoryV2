import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuotedChangeLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedLoop

/-! # A nonidentity translation in coherent expression transport

## Implementation notes

Use the same restoration squares as the support restriction.
The matrix action detects the translation, independently of
its effect on individual columns.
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
    {T U : Over (Spec (.of k))} (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "d" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J d
local notation "arrow" => coefficientBaseArrow f decl

/-- Theorem 8.6. Every loop over a nonidentity translation gives
a genuine nonidentity comparison word after coefficient change. -/
theorem framedSyntax_nonidentity (X : Σ i, RecordedCandidate decl i)
    (m : RecordedMatrixHom J decl X X) (h : m.1 ≠ 𝟙 X.1) :
    letI := M
    letI := N
    ((framedSyntaxFamily J).map (arrow).toLoc).toFunctor.map
      ((framedRestoration J decl).map m) ≠ 𝟙 _ := by
  letI := M
  letI := N
  have keep := quotedChange_nonidentity (A := Σ i, RecordedCandidate decl i)
    (B := FramedSyntax J decl) (C := Σ i, RecordedCandidate d i)
    (D := FramedSyntax J d) (a := X)
    (framedRestoration J decl) (framedNormalForm J decl)
    (framedRestorationIso J decl) (framedRestoration J d) (framedNormalForm J d)
    (framedRestorationIso J d) (coefficientRecorded J f decl)
    ((framedSyntaxFamily J).map (arrow).toLoc).toFunctor (framedSyntaxFamily_map J f decl)
    m (recordedLoop_nonidentity J f decl X m h)
  intro e
  exact keep e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
