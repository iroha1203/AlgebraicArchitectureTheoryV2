import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeEquiv

/-! # The actual endpoint of a whole comparison and its local reader -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Reindex the target by the common presentation in Definition 8.5 to read the global endpoint at a
source vertex. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- Use shape equality and the target chart laws to descend the reindexed paths to the quotient of
Definition 8.5. -/
private abbrev comparisonTargetRelations :=
  polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws

/-- Use both descended diagrams and the specified theory isomorphisms to type the endpoint reader of
Theorem 8.6. -/
private abbrev wholeEndpointComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws (comparisonTargetRelations E shape) α

variable (W : wholeEndpointComparison D E shape α)

/-- The whole Execution comparison supplies the actual global endpoint
on the original two descended models. -/
def originalWholeEndpoint (z : P.shape.Vertex) :
    SheafPolynomialEndpointIso (a z) (D.globalModel z) (E.globalModel ((comparisonQuiver shape).obj z)) :=
  PolynomialCandidateGlobalHom.readEndpoint D.localDiagram E.localDiagram
    (comparisonQuiver shape) D.originalPointLocalLaws E.originalPointLocalLaws
    (comparisonTargetRelations E shape) a α ha W z

/-- The local reader of the same whole comparison is its actual global
endpoint restricted through the original two vertex counits. -/
theorem originalWholeEndpoint_read (z : P.shape.Vertex) (r : cover.I₀) :
    (((D.originalChartWholeHomEquiv E shape a α ha q).symm W).val z).val r =
      polynomialCandidateRestrictEndpoint (P.equation z) (Q.equation ((comparisonQuiver shape).obj z))
        (P.rank z) (Q.rank ((comparisonQuiver shape).obj z)) (P.degree z).toSheaf
        (Q.degree ((comparisonQuiver shape).obj z)).toSheaf cover (D.vertexData z)
        (E.vertexData ((comparisonQuiver shape).obj z)) (a z)
        (D.originalWholeEndpoint E shape a α ha W z) r := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
