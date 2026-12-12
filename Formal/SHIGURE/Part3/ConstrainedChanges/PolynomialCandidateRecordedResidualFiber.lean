import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateResidualDiagramEntries
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixFiber

/-! # The coefficient fiber at an arbitrary index arrow

## Implementation notes

Apply the named equations directly to the GL solutions. The
original vertex, sort and incidence are kept for every name.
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
    (D E : Σ i, RecordedCandidate decl i) (φ : D.1 ⟶ E.1)

open PolynomialCandidateRefinedEndpointGL

local notation "read" => readRecordedCandidate decl
local notation "A" => (Sigma.fst (Sigma.snd D))
local notation "B" => (Sigma.fst (Sigma.snd E))
local notation "ρ" => PolynomialCandidateCommonShape.quiverOfEq
  (Eq.trans (same (Sigma.fst D)) (Eq.symm (same (Sigma.fst E))))
local notation "a" => originalIndexVertexInterpretation J.theory φ
local notation "α" => originalIndexVertexTheoryIso J.theory φ
local notation "ha" => originalIndexVertexInterpretation_arrow J.theory φ
local notation "q" => indexedComparisonGenerator J φ
local notation "ranks" => indexedComparisonRank J φ
local notation "pin" => independentIndexedPins J read D E φ

/-- Definition 8.5. Add the original matrix equations of every
pin to the coefficient solutions of the diagram. -/
abbrev RecordedResidualFiber :=
  {G : (A).ResidualDiagram B ρ a α ha q ranks //
    ∀ (p : independentIndexedMarkNames J read D) r,
      PinMatrixSquare ((A).comparisonCover B)
        (fun i => (A).sourceFrame B (pin p).vertex i (pin p).sort)
        (fun i => (A).targetFrame B ρ a ranks (pin p).vertex i (pin p).sort)
        (pin p).source (pin p).target r (((G.val (pin p).vertex).val r).val (pin p).sort)}

/-- Theorem 8.6. Converting coefficient solutions to charts
preserves the same comparison at each named sort. -/
def recordedResidualFiberEquiv :
    RecordedResidualFiber J decl D E φ ≃ RecordedMatrixFiber J decl D E φ := by
  refine Equiv.subtypeEquiv ((A).residualDiagramEquiv B ρ a α ha q ranks) ?_
  intro G
  simp only [MarkedAffineCandidate.residualDiagramEquiv_entries]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
