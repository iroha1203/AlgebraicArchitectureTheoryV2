import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons

/-! # The original ranked fixed labels for endpoint probes -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = Q} (J : OriginalDiagramIndex P Q same) (z : Q.Vertex)

/-- The original fixed labels at this vertex with their prescribed ranks
and action along the original index. -/
abbrev originalFixedProbeLabels := J.fixed.toRankedLabels J.rank_map z

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
