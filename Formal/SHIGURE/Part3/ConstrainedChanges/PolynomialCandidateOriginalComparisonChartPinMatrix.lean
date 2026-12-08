import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonPinMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonOverlap

/-! # A chart pin equation in the original GL and original frames -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies RealizationFamilies.Quotient
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (r : cover.I₀) (z : P.shape.Vertex) (w : Q.shape.Vertex)
    (a : Interpretation (P.theory z) (Q.theory w))
    (ranks : ∀ s, Q.rank w (a.onSort s) = P.rank z s)
    (G : ChartVertexGL D E r z w a ranks) (s : (P.signature z).SortType)
    {l : ℕ}
    (source : Marked.freeModuleSheaf (cover.X r) l ⟶ (D.model r z).str.carrier s)
    (target : Marked.freeModuleSheaf (cover.X r) l ⟶ (E.model r w).str.carrier (a.onSort s))

/-- A pin on the original local models is preserved exactly when the
original GL multiplies its entire source matrix to its target matrix. -/
theorem chartVertexPin_iff_matrix :
    source ≫ ((D.chartVertexEndpoint E r z w a ranks G).onSort s).hom = target ↔
      (G.matrices s).val * freeChartLinearMapMatrixEquiv (Iso.refl _) (D.frame r z s) source =
        freeChartLinearMapMatrixEquiv (Iso.refl _)
          (rankFrame (ranks s) (E.frame r w (a.onSort s))) target := by
  let f := D.frame r z s
  let g := rankFrame (ranks s) (E.frame r w (a.onSort s))
  let X := cover.X r
  let m := P.rank z s
  let U := (freeSheafAutomorphismMulEquiv X m).symm (G.matrices s)
  let H := ((D.chartVertexEndpoint E r z w a ranks G).onSort s).hom
  have reading : H = f.inv ≫ U.hom ≫ g.hom := by
    have read := D.chartVertexEndpoint_onSort_gl E r z w a ranks G s
    rw [E.targetFrame_rankFrame (P := P) z w a ranks r s] at read
    exact read
  have matrix : freeChartLinearMapMatrixEquiv f g H = (G.matrices s).val := by
    rw [freeChartLinearMapMatrixEquiv_apply, reading]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    exact (freeSheafLinearMapMatrix_automorphism X m U).trans
      (congrArg Units.val ((freeSheafAutomorphismMulEquiv X m).apply_symm_apply (G.matrices s)))
  have pin := originalComparisonPin_eq_iff_matrix f g H source target
  rw [matrix] at pin
  exact pin

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
