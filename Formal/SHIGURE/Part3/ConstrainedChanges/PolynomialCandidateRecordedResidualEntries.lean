import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedResidualHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedIndexedFrame

/-! # Reading the original GLs from a coefficient solution

## Implementation notes

Use the existing entry on the recorded Hom. This makes
its frame action, pullback and matrix products available
without any new definitions of these operations.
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

local notation "A" => (Sigma.fst (Sigma.snd D))
local notation "B" => (Sigma.fst (Sigma.snd E))
local notation "ρ" => PolynomialCandidateCommonShape.quiverOfEq
  (Eq.trans (same (Sigma.fst D)) (Eq.symm (same (Sigma.fst E))))
local notation "a" => originalIndexVertexInterpretation J.theory
local notation "α" => originalIndexVertexTheoryIso J.theory
local notation "ha" => originalIndexVertexInterpretation_arrow J.theory
local notation "q" => indexedComparisonGenerator J
local notation "ranks" => indexedComparisonRank J

/-- Theorem 8.6. Every GL read by the evaluation in the original
frames is the supplied coefficient solution at that chart and sort. -/
theorem recordedResidualEquiv_entry (G : RecordedResidualHom J decl D E)
    (z : (P D.1).shape.Vertex) (r : (D.2.1.comparisonCover E.2.1).I₀)
    (s : ((P D.1).signature z).SortType) :
    recordedEntry J decl D E (recordedResidualEquiv J decl D E G) z r s =
      (((G.2.val.val z).val r).val s) := by
  obtain ⟨φ, K⟩ := G
  exact congrFun ((A).residualDiagramEquiv_entries B ρ (a φ) (α φ) (ha φ)
    (q φ) (ranks φ) K.val z r) s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
