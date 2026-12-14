import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinTransport

/-! # The original fixed marks of an arbitrary whole Execution comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Transport the fixed block's vertex along the common shape for the identification equation of
Definition 8.5. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- Use chart laws and theory isomorphisms to type whole comparisons for the fixed mark test of
Theorem 8.6. -/
private abbrev wholeChartComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : wholeChartComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

variable (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)
    (b' : Q.FixedBlock) (s' : (Q.fixedSignature b').SortType)
    (atVertex : Q.fixedVertex b' = (comparisonQuiver shape).obj (P.fixedVertex b))
    (atSort : cast (congrArg (fun z => (Q.signature z).SortType) atVertex)
      ((Q.fixedNames b').val.onSort s') = (a (P.fixedVertex b)).onSort ((P.fixedNames b).val.onSort s))

/-- Use the prescribed fixed inclusion to locate the source pin in the ambient carrier of Definition
8.5. -/
private abbrev fixedPinSort := (P.fixedNames b).val.onSort s
/-- Locate the expected target of a source fixed vertex using the given shape equality of Definition
8.5. -/
private abbrev fixedPinTargetVertex := (comparisonQuiver shape).obj (P.fixedVertex b)

include atVertex atSort ranks in
/-- Use the matched vertex and sort with both rank conditions to align fixed pin matrices in Theorem
8.6. -/
private theorem comparisonFixedRank : Q.fixedRank b' s' = P.fixedRank b s :=
  fixedPinRankOfVertex b' s' atVertex atSort ((ranks (P.fixedVertex b) (fixedPinSort b s)).trans (P.fixedRanks b s))

include q in
/-- The actual descended fixed marks commute with the arbitrary whole
comparison exactly when its recovered GL carries each original fixed pin
matrix to the corresponding original target fixed pin matrix.

For Theorem 8.6 the comparison is the original whole execution isomorphism. The common shape, vertex theory isomorphisms and their generator compatibility come from Definition 8.5. The representative equalities connect the actual interpretations to those theory isomorphisms. -/
theorem originalWholeFixedPin_iff_matrix :
    D.originalFixedComparisonPin b s ≫ ((D.originalWholeEndpoint E shape a α ha W (P.fixedVertex b)).onSort (fixedPinSort b s)).hom =
        E.originalFixedPinAt b' s' atVertex atSort (comparisonFixedRank shape a ranks b s b' s' atVertex atSort) ↔
      ∀ r : cover.I₀,
        ((D.originalWholeChartGL E shape a α ha W ranks (P.fixedVertex b) r).matrices (fixedPinSort b s)).val *
          freeChartLinearMapMatrixEquiv (Iso.refl _) (D.frame r (P.fixedVertex b) (fixedPinSort b s))
            (D.originalLocalFixedComparisonPin b s r) =
          freeChartLinearMapMatrixEquiv (Iso.refl _)
            (rankFrame (ranks (P.fixedVertex b) (fixedPinSort b s))
              (E.frame r (fixedPinTargetVertex shape b) ((a (P.fixedVertex b)).onSort (fixedPinSort b s))))
            (E.originalLocalFixedPinAt b' s' atVertex atSort
              (comparisonFixedRank shape a ranks b s b' s' atVertex atSort) r) := by
  let rank := comparisonFixedRank shape a ranks b s b' s' atVertex atSort
  refine (D.originalWholeChartPin_iff_matrix E shape a α ha q W ranks (P.fixedVertex b) (fixedPinSort b s)
    (D.originalFixedComparisonPin b s) (E.originalFixedPinAt b' s' atVertex atSort rank)).trans ?_
  apply forall_congr'
  intro r
  rw [D.originalChartPin_fixed b s r, E.originalChartPin_fixedAt b' s' atVertex atSort rank r]

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
