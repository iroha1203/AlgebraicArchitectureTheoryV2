import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeEndpointReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertexOriginalReverse

/-! # The original chart GL of an arbitrary whole Execution comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Use the common shape of Definition 8.5 to locate the interpreted target when extracting chart
matrices. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- Fix the chart laws and theory components of the whole comparisons used for GL recovery in
Theorem 8.6. -/
private abbrev wholeChartComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : wholeChartComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

/-- Restrict a global endpoint along the given cover map to read its GL in the original chart frames
of Theorem 8.6. -/
private abbrev restrictedWholeEndpoint (z : P.shape.Vertex) (r : cover.I₀) :
    SheafPolynomialEndpointIso (a z) (D.model r z) (E.model r ((comparisonQuiver shape).obj z)) :=
  polynomialCandidateRestrictEndpoint (P.equation z) (Q.equation ((comparisonQuiver shape).obj z))
    (P.rank z) (Q.rank ((comparisonQuiver shape).obj z)) (P.degree z).toSheaf
    (Q.degree ((comparisonQuiver shape).obj z)).toSheaf cover (D.vertexData z)
    (E.vertexData ((comparisonQuiver shape).obj z)) (a z)
    (D.originalWholeEndpoint E shape a α ha W z) r

/-- Theorem 8.6 reads the entire GL family from an arbitrary whole Execution
comparison. Definition 8.5 supplies the common shape and theory components.
The corresponding ranks type the matrices in the original frames. The
given whole comparison supplies the overlap and generator conditions via
`originalWholeChartGL_overlap` and `originalWholeChartGL_generator`. -/
def originalWholeChartGL (z : P.shape.Vertex) (r : cover.I₀) :
    ChartVertexGL D E r z ((comparisonQuiver shape).obj z) (a z) (ranks z) :=
  D.chartVertexOfActual E r z ((comparisonQuiver shape).obj z) (a z) (ranks z)
    (restrictedWholeEndpoint D E shape a α ha W z r)

/-- The GL realizes the full original local endpoint of the whole
comparison, including the inverse and all primitive operations. -/
theorem originalWholeChartGL_endpoint (z : P.shape.Vertex) (r : cover.I₀) :
    D.chartVertexEndpoint E r z ((comparisonQuiver shape).obj z) (a z) (ranks z)
        (D.originalWholeChartGL E shape a α ha W ranks z r) =
      (((D.originalChartWholeHomEquiv E shape a α ha q).symm W).val z).val r := by
  have recovered := (D.chartVertexActualEquiv E r z ((comparisonQuiver shape).obj z)
    (a z) (ranks z)).apply_symm_apply (restrictedWholeEndpoint D E shape a α ha W z r)
  exact recovered.trans (D.originalWholeEndpoint_read E shape a α ha q W z r).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
