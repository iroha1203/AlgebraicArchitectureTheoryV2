import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexMatrices
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedWholeHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartGeneratorSquare

/-! # Mixed generator equations for marked candidate matrices

## Implementation notes

In Theorem 8.6 the original generators have rectangular matrices,
whereas the comparison at each vertex is invertible. Check their
products on the very same refinement as the vertex overlaps.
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
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge ρ e)))
    (ranks : ∀ z s, Q.rank (ρ.obj z) ((a z).onSort s) = P.rank z s)

open PolynomialCandidateRefinedEndpointGL

local notation "R" => D.comparisonCover F
local notation "src" => D.sourceFrame F
local notation "dst" => D.targetFrame F ρ a ranks

/-- The matrix comparisons of Theorem 8.6 before pin constraints use
the generator equations of Definition 8.5 at every common chart. -/
abbrev DiagramMatrices :=
  {G : ∀ z, D.VertexMatrices F ρ a ranks z //
    ∀ (e : P.shape.Edge) (r : (R).I₀),
    chartGeneratorMatrixSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
      ((D.evaluate.val.edge e).pullback ((R).f r))
      ((F.evaluate.val.edge (targetEdge ρ e)).pullback ((R).f r)) (q e)
      (src e.1 r) (src e.2.1 r) (dst e.1 r) (dst e.2.1 r)
      ((G e.1).val r).matrices ((G e.2.1).val r).matrices}

/-- For Theorem 8.6 faithful reflection on the common cover of
Proposition 7.9 identifies every rectangular matrix square with the
original mixed square, using the rank transport of the translation. -/
def diagramMatricesEquiv :
    D.DiagramMatrices F ρ a α ha q ranks ≃ D.VertexComparison F ρ a α ha q := by
  refine Equiv.subtypeEquiv (Equiv.piCongrRight (D.vertexMatricesEquiv F ρ a ranks)) ?_
  intro G
  apply forall_congr'
  intro e
  refine Iff.trans ?_ (originalGeneratorSquare_iff_pullback R _ _ _ _ _ _ _ _ _).symm
  apply forall_congr'
  intro r
  change _ ↔ SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    ((D.evaluate.val.edge e).pullback ((R).f r))
    ((F.evaluate.val.edge (targetEdge ρ e)).pullback ((R).f r)) (q e)
    ((D.vertexMatricesEquiv F ρ a ranks e.1 (G e.1)).pullback ((R).f r),
      (D.vertexMatricesEquiv F ρ a ranks e.2.1 (G e.2.1)).pullback ((R).f r))
  rw [D.vertexMatricesEquiv_recovers F ρ a ranks e.1 (G e.1) r,
    D.vertexMatricesEquiv_recovers F ρ a ranks e.2.1 (G e.2.1) r]
  exact chartGeneratorMatrixSquare_iff (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    ((D.evaluate.val.edge e).pullback ((R).f r))
    ((F.evaluate.val.edge (targetEdge ρ e)).pullback ((R).f r)) (q e)
    (src e.1 r) (src e.2.1 r) (dst e.1 r) (dst e.2.1 r)
    ((G e.1).val r).matrices ((G e.2.1).val r).matrices
    ((G e.1).val r).evaluate ((G e.2.1).val r).evaluate
    ((G e.1).val r).evaluate_onSort ((G e.2.1).val r).evaluate_onSort

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
