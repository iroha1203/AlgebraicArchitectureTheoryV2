import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedResidualFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixGroupoid

/-! # The full Hom in terms of coefficient equations

## Implementation notes

Form the sum over the original arrows before passing to
the marked comparison. No faithfulness of the action is used.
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
    (D E : Σ i, RecordedCandidate decl i)

local notation "read" => readRecordedCandidate decl
local notation "H" => independentMarkedGroupoid J read

/-- Definition 8.5. All coefficient solutions over all original
arrows, including arrows acting equally on the data. -/
abbrev RecordedResidualHom := Σ φ : D.1 ⟶ E.1, RecordedResidualFiber J decl D E φ

/-- Theorem 8.6. The coefficient presentation is bijective
on the complete matrix Hom. -/
def recordedResidualEquiv :
    RecordedResidualHom J decl D E ≃ RecordedMatrixHom J decl D E :=
  Equiv.sigmaCongrRight (recordedResidualFiberEquiv J decl D E)

/-- Theorem 8.6. Every independent comparison determines and is
determined by its solution of the coefficient equations. -/
def recordedResidualHomEquiv :
    letI := H
    RecordedResidualHom J decl D E ≃ (D ⟶ E) :=
  (recordedResidualEquiv J decl D E).trans (recordedMatrixHomEquiv J decl D E)

/-- Theorem 8.6. The bijection retains the actual translation. -/
theorem recordedResidualHomEquiv_index (G : RecordedResidualHom J decl D E) :
    letI := H
    (recordedResidualHomEquiv J decl D E G).val.index = G.1 :=
  recordedMatrixHomEquiv_index J decl D E (recordedResidualEquiv J decl D E G)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
