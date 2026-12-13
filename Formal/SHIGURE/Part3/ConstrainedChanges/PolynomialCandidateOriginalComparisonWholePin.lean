import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonChartPinMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonPinDescent

/-! # Original pin equations on an arbitrary whole Execution comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies
open PolynomialCandidateComparisonFrames

section ChartPin

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (r : cover.I₀) (z : P.shape.Vertex)
    (s : (P.signature z).SortType) {l : ℕ}

/-- Pull back all original pin vectors through the same vertex counit used
by the independently constructed whole comparison reader. -/
def originalChartPin (p : Marked.freeModuleSheaf T.left l ⟶ (D.globalModel z).str.carrier s) :
    Marked.freeModuleSheaf (cover.X r) l ⟶ (D.model r z).str.carrier s :=
  (freeModuleSheafPullbackIso (cover.f r) l).inv ≫ (Scheme.Modules.pullback (cover.f r)).map p ≫
    (polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
      cover (D.vertexData z) r s).hom

end ChartPin

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Transport the source vertex by the common shape to type the target of every pin column in
Definition 8.5. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- Use chart laws and theory components to compare a global pin with its matrix equations in
Theorem 8.6. -/
private abbrev wholeChartComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : wholeChartComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

variable {l : ℕ} (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (source : Marked.freeModuleSheaf T.left l ⟶ (D.globalModel z).str.carrier s)
    (target : Marked.freeModuleSheaf T.left l ⟶
      (E.globalModel ((comparisonQuiver shape).obj z)).str.carrier ((a z).onSort s))

include q in
/-- Preservation of a specified global pin by any actual whole comparison
is exactly its full matrix equation on all actual cover members. The
pin is read through the same original vertex counits as the recovered GL. -/
theorem originalWholeChartPin_iff_matrix :
    source ≫ ((D.originalWholeEndpoint E shape a α ha W z).onSort s).hom = target ↔
      ∀ r : cover.I₀,
        ((D.originalWholeChartGL E shape a α ha W ranks z r).matrices s).val *
          freeChartLinearMapMatrixEquiv (Iso.refl _) (D.frame r z s)
            (D.originalChartPin r z s source) =
          freeChartLinearMapMatrixEquiv (Iso.refl _)
            (rankFrame (ranks z s) (E.frame r ((comparisonQuiver shape).obj z) ((a z).onSort s)))
            (E.originalChartPin r ((comparisonQuiver shape).obj z) ((a z).onSort s) target) := by
  let w := (comparisonQuiver shape).obj z
  let c := D.originalWholeEndpoint E shape a α ha W z
  refine (polynomialCandidatePin_iff_local (P.equation z) (Q.equation w) (P.rank z) (Q.rank w)
    (P.degree z).toSheaf (Q.degree w).toSheaf cover (D.vertexData z) (E.vertexData w)
    (a z) c s l source target).trans ?_
  apply forall_congr'
  intro r
  let eSrc := polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
    cover (D.vertexData z) r s
  let eDst := polynomialDescendedLocalCarrierIso (Q.equation w) (Q.rank w) (Q.degree w).toSheaf
    cover (E.vertexData w) r ((a z).onSort s)
  let F := Scheme.Modules.pullback (cover.f r)
  have read := D.originalWholeEndpoint_read E shape a α ha q W z r
  have realized := D.originalWholeChartGL_endpoint E shape a α ha q W ranks z r
  have normalized := originalComparisonPin_normalize (freeModuleSheafPullbackIso (cover.f r) l)
    eSrc eDst (F.map source) (F.map target)
    ((polynomialCandidateRestrictEndpoint (P.equation z) (Q.equation w) (P.rank z) (Q.rank w)
      (P.degree z).toSheaf (Q.degree w).toSheaf cover (D.vertexData z) (E.vertexData w) (a z) c r).onSort s).hom
    (D.originalChartPin r z s source) (E.originalChartPin r w ((a z).onSort s) target) rfl rfl
  change _ = polynomialCandidateRestrictEndpoint (P.equation z) (Q.equation w) (P.rank z) (Q.rank w)
    (P.degree z).toSheaf (Q.degree w).toSheaf cover (D.vertexData z) (E.vertexData w) (a z) c r at read
  rw [← (realized.trans read)] at normalized ⊢
  exact normalized.trans (D.chartVertexPin_iff_matrix E r z w (a z) (ranks z)
    (D.originalWholeChartGL E shape a α ha W ranks z r) s
    (D.originalChartPin r z s source) (E.originalChartPin r w ((a z).onSort s) target))

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
