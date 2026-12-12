import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCandidateEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonRefinementFrames

/-! # Raw vertex comparisons of the evaluated candidates

## Implementation notes

Use the actual descended models of the candidate arrays in the whole
comparison classifier. Both the execution and the generator action are
the ones used in the independent evaluation of Theorem 8.6.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateGlobalHom
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames PolynomialCandidateCommonRefinement

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (D : MarkedAffineCandidate P T) (F : MarkedAffineCandidate Q T)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (h : OriginalRestrictedRelations F.evaluate.val ρ)
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge ρ e)))

/-- For Theorem 8.6, the mixed overlap from Proposition 7.9 supplies
the laws of the same descent data used for the candidate evaluation. -/
theorem nativeLaws : D.D.nativeDiagram.Laws :=
  D.D.matrix_iff_native_laws.mp D.overlap

/-- The vertex description of a comparison in Theorem 8.6 imposes the
original generator squares for the specified theory isomorphisms. -/
abbrev VertexComparison :=
  {b : ∀ z : P.shape.Vertex, SheafPolynomialEndpointIso (a z)
      (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z)) //
    ∀ e : P.shape.Edge, SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      (D.evaluate.val.edge e) (F.evaluate.val.edge (targetEdge ρ e)) (q e) (b e.1, b e.2.1)}

/-- Theorem 8.6 on the execution quotient before the pin equations.
The relation witness for the reindexed target comes from its shape. -/
def vertexComparisonEquiv :
    D.VertexComparison F ρ a α ha q ≃
    IndependentOriginalWholeHom D.evaluate.val F.evaluate.val D.evaluate.property ρ h α :=
  PolynomialCandidateGlobalHom.homEquiv D.D.nativeDiagram F.D.nativeDiagram ρ
    D.nativeLaws F.nativeLaws h a α ha q

/-- The inverse of the comparison step of Theorem 8.6 reads each actual
endpoint of the given original execution isomorphism at the chosen theory. -/
theorem vertexComparisonEquiv_endpoint (b : D.VertexComparison F ρ a α ha q) (z : P.shape.Vertex) :
    readIndependentEndpoint D.evaluate.val F.evaluate.val D.evaluate.property ρ h a α ha
      (D.vertexComparisonEquiv F ρ h a α ha q b) z = b.val z :=
  congrArg (fun c : D.VertexComparison F ρ a α ha q => c.val z)
    ((D.vertexComparisonEquiv F ρ h a α ha q).symm_apply_apply b)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
