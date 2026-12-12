import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedEntryProduct

/-! # Identity in different chart frames

## Implementation notes

On the pairwise cover of an object with itself the two frames
can differ. In that case the stored identity is the transition
between them. The unit GL occurs exactly when the frames agree.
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
    (D : Σ i, RecordedCandidate decl i)

open PolynomialCandidateNativePins

variable (z : (P D.1).shape.Vertex) (r : (D.2.1.comparisonCover D.2.1).I₀)
    (s : ((P D.1).signature z).SortType)

local notation "M" => recordedMatrixGroupoid J decl
local notation "v" => vertexOfEq (same (Sigma.fst D)) z
local notation "R" => MarkedAffineCandidate.comparisonCover
    (Sigma.fst (Sigma.snd D)) (Sigma.fst (Sigma.snd D))
local notation "p" => recordedSource J decl D D z r s

/-- For Theorem 8.6 the recorded identity acts by the change
of basis between the actual pair of frames of Definition 8.5. -/
theorem recordedEntry_transition :
    letI := M
    p = frameAction (recordedTarget J decl D D (𝟙 D) z r s)
      (recordedEntry J decl D D (𝟙 D) z r s) := by
  letI := M
  have act := recordedAt_frame J decl D D (𝟙 D) z r s
  have unit := recordedAt_identity (recordedAt J decl ((R).f r) v) (D := D) p
  exact (frameAction_one p).symm.trans (unit.symm.trans act)

/-- The recorded identity of Theorem 8.6 is the unit matrix exactly
in matching labelled frames. No global basis is required. -/
theorem recordedEntry_identity_iff :
    letI := M
    recordedEntry J decl D D (𝟙 D) z r s = 1 ↔ p = recordedTarget J decl D D (𝟙 D) z r s := by
  letI := M
  let w := recordedTarget J decl D D (𝟙 D) z r s
  have act := recordedEntry_transition J decl D z r s
  constructor
  · intro h
    exact act.trans ((congrArg (frameAction w) h).trans (frameAction_one w))
  · intro h
    exact frameAction_injective w (recordedTarget_isIso J decl D D (𝟙 D) z r s)
      (act.symm.trans (h.trans (frameAction_one w).symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
