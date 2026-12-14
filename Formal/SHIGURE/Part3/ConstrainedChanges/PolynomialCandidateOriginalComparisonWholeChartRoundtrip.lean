import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWhole
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartGenerator

/-! # Reconstruct the arbitrary whole comparison from its original chart GLs -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Use shape equality to reindex the target throughout reconstruction from chart matrices in
Theorem 8.6. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- The chart laws and given theory components determine the type of comparisons recovered by gluing
in Theorem 8.6. -/
private abbrev wholeChartComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : wholeChartComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

/-- Theorem 8.6 recovers the whole original comparison after reading its charts.
Definition 8.5 fixes the common shape and specified theory components. The
rank equalities type the original frames. Overlap and generator equations
are derived from the same whole comparison. -/
theorem originalWholeChartGL_roundtrip :
    D.originalChartWholeComparison E shape a α ha q ranks
      (D.originalWholeChartGL E shape a α ha W ranks)
      (D.originalWholeChartGL_overlap E shape a α ha q W ranks)
      (D.originalWholeChartGL_generator E shape a α ha q W ranks) = W := by
  let eval := D.originalChartWholeHomEquiv E shape a α ha q
  let C := D.originalChartLocalComparison E (comparisonQuiver shape) a ranks α ha q
    (D.originalWholeChartGL E shape a α ha W ranks)
    (D.originalWholeChartGL_overlap E shape a α ha q W ranks)
    (D.originalWholeChartGL_generator E shape a α ha q W ranks)
  have localRecovered : C = eval.symm W := by
    apply Subtype.ext
    funext z
    apply Subtype.ext
    funext r
    exact D.originalWholeChartGL_endpoint E shape a α ha q W ranks z r
  exact (congrArg (fun c => eval c) localRecovered).trans (eval.apply_symm_apply W)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
