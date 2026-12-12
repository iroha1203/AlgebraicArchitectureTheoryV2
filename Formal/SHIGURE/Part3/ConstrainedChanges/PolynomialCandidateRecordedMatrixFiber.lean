import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedPinEquation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedMatrixData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidate

/-! # All matrix comparisons at one original translation arrow

## Implementation notes

Use the index action on every independent name, including both kinds
of shared incidence. The source and target charts are those of the
given recorded objects. No choice of a native comparison occurs
among the matrices defining this Hom.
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
local notation "ρ" => PolynomialCandidateCommonShape.quiverOfEq (Eq.trans (same (Sigma.fst D)) (Eq.symm (same (Sigma.fst E))))
local notation "a" => originalIndexVertexInterpretation J.theory φ
local notation "α" => originalIndexVertexTheoryIso J.theory φ
local notation "ha" => originalIndexVertexInterpretation_arrow J.theory φ
local notation "q" => indexedComparisonGenerator J φ
local notation "ranks" => indexedComparisonRank J φ
local notation "pin" => independentIndexedPins J read D E φ

/-- Theorem 8.6 uses all actual GL matrices over a specified translation,
with the overlap, generator and named equations of Definition 8.5. -/
abbrev RecordedMatrixFiber :=
  {G : (A).DiagramMatrices B ρ a α ha q ranks //
    ∀ (p : independentIndexedMarkNames J read D) r,
      PinMatrixSquare ((A).comparisonCover B)
        (fun i => (A).sourceFrame B (pin p).vertex i (pin p).sort)
        (fun i => (A).targetFrame B ρ a ranks (pin p).vertex i (pin p).sort)
        (pin p).source (pin p).target r (((G.val (pin p).vertex).val r).matrices (pin p).sort)}

/-- The original indexed names in Definition 8.5 have exactly their
matrix equations on the common refinement of Theorem 8.6. -/
def recordedMatrixFiberEquiv :
    RecordedMatrixFiber J decl D E φ ≃
    {W : IndependentWholeAtIndex J.theory φ (A).evaluate.val (B).evaluate.val
      (A).evaluate.property (B).evaluate.property //
      ∀ p, independentIndexedPinEquation J read φ D.2 E.2 (pin p) W} := by
  let h := independentIndexedTargetRelations (alignment := same) (i := D.1) (j := E.1)
    (B).evaluate.val (B).evaluate.property
  exact Equiv.subtypeEquiv ((A).wholeComparisonEquiv B ρ h a α ha q ranks)
    (fun G => forall_congr' (fun p => ((A).pinEquation_iff B ρ h a α ha q ranks (pin p) G).symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
