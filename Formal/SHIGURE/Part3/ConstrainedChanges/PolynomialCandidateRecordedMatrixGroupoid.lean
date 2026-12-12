import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMatrixGroupoidTransport

/-! # Evaluation of all recorded matrix comparisons

## Implementation notes

The Hom sets of Theorem 8.6 are the disjoint sums over the actual
index arrows of the independent GL families. Transfer identities,
composition and inverses along the comparison bijection. This gives
the intermediate groupoid on the original chart objects.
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

/-- This is the matrix Hom of Theorem 8.6 with its original translation,
including distinct arrows that induce identical actions on names. -/
abbrev RecordedMatrixHom := Σ φ : D.1 ⟶ E.1, RecordedMatrixFiber J decl D E φ

/-- In Theorem 8.6 the whole marked comparisons of the two evaluations
are in bijection with the literal matrix Hom over all index arrows. -/
def recordedMatrixHomEquiv :
    letI := H
    RecordedMatrixHom J decl D E ≃ (D ⟶ E) :=
  (Equiv.sigmaCongrRight (recordedMatrixFiberEquiv J decl D E)).trans
    (independentIndexedNativeHomEquiv J read D E)

/-- The translation of each evaluated comparison in Theorem 8.6 is the
actual input arrow of Definition 8.5. -/
theorem recordedMatrixHomEquiv_index (G : RecordedMatrixHom J decl D E) :
    letI := H
    (recordedMatrixHomEquiv J decl D E G).val.index = G.1 :=
  (independentIndexedMarkedNativeFiberEquiv J read D E G.1
    (recordedMatrixFiberEquiv J decl D E G.1 G.2)).property

/-- The matrix groupoid for Theorem 8.6 has the recorded arrays as
objects and the original compatible GL families of Definition 8.5 as arrows. -/
def recordedMatrixGroupoid : Groupoid (Σ i, RecordedCandidate decl i) := by
  letI := H
  exact matrixGroupoid (RecordedMatrixHom J decl) (recordedMatrixHomEquiv J decl)

/-- For Theorem 8.6 the two-sided comparison bijection gives the first
equivalence, preserving the original object and acting on all arrows. -/
def recordedMatrixEquivalence :
    @CategoryTheory.Equivalence (Σ i, RecordedCandidate decl i) (Σ i, RecordedCandidate decl i)
      (recordedMatrixGroupoid J decl).toCategory (H).toCategory := by
  letI := H
  exact matrixEvaluationEquivalence (RecordedMatrixHom J decl) (recordedMatrixHomEquiv J decl)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
