import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonParameterPinIndexed
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartGL

/-! # The retained parameter condition on the same whole Execution comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- The whole comparison carries the given source parameter to its
prescribed vertex in the common shape. -/
abbrev wholeParameterTargetVertex {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    (shape : P.shape = Q.shape) (sourceParameter : P.Parameter) : Q.shape.Vertex :=
  (PolynomialCandidateCommonShape.quiverOfEq shape).obj (P.parameterVertex sourceParameter)

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Use the common presentation to type the interpretation carrying a named parameter in Definition
8.5. -/
private abbrev parameterComparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z, Interpretation (P.theory z) (Q.theory ((parameterComparisonQuiver shape).obj z)))
    (α : ∀ z, P.theory z ≅ Q.theory ((parameterComparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (parameterComparisonQuiver shape) e)))

/-- Fix both diagrams' chart laws and theory components to test parameter preservation in Theorem
8.6. -/
private abbrev parameterWholeComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (parameterComparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : parameterWholeComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((parameterComparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)
    (p : P.Parameter) (p' : Q.Parameter)

local notation "sourceVertex" => P.parameterVertex p
local notation "sourceSort" => P.parameterSort p
local notation "targetVertex" => wholeParameterTargetVertex (P := P) (Q := Q) shape p

/-- Project the comparison to the source parameter's vertex to state the global section equation of
Definition 8.5. -/
private abbrev wholeParameterEndpoint :=
  D.originalWholeEndpoint E shape a α ha W sourceVertex

/-- Rebuild the parameter map in matched local frames from the GL extracted in Theorem 8.6. -/
private abbrev chartParameterEndpoint (r : cover.I₀) :=
  D.chartVertexEndpoint E r sourceVertex targetVertex (a sourceVertex) (ranks sourceVertex)
    (D.originalWholeChartGL E shape a α ha W ranks sourceVertex r)

/-- Use both vertex descent data to restrict the global parameter endpoint to a cover member in
Theorem 8.6. -/
private abbrev restrictedWholeParameterEndpoint (r : cover.I₀) :=
  polynomialCandidateRestrictEndpoint (P.equation sourceVertex) (Q.equation targetVertex)
    (P.rank sourceVertex) (Q.rank targetVertex) (P.degree sourceVertex).toSheaf
    (Q.degree targetVertex).toSheaf cover (D.vertexData sourceVertex) (E.vertexData targetVertex)
    (a sourceVertex) (wholeParameterEndpoint D E shape a α ha W p) r

include q in
/-- Use generator compatibility to equate the rebuilt and restricted parameter endpoints in Theorem
8.6. -/
private theorem chartParameterEndpoint_eq_readout (r : cover.I₀) :
    chartParameterEndpoint D E shape a α ha W ranks p r =
      restrictedWholeParameterEndpoint D E shape a α ha W p r :=
  (D.originalWholeChartGL_endpoint E shape a α ha q W ranks sourceVertex r).trans
    (D.originalWholeEndpoint_read E shape a α ha q W sourceVertex r)

include q in
/-- An arbitrary original whole comparison preserves a retained parameter
exactly when its own recovered chart GL preserves the same named original
local parameters on every member of the actual cover. -/
theorem originalWholeParameterComparison_iff_chart
    (nameEq : comparedParameterPosition (P := P) (Q := Q) p targetVertex (a sourceVertex) =
      parameterPosition Q p') :
    D.originalDescendedParameter p ≫
        ((wholeParameterEndpoint D E shape a α ha W p).onSort sourceSort).hom =
      E.originalParameterNamedTarget p' (comparedParameterPosition (P := P) (Q := Q) p targetVertex (a sourceVertex)) nameEq ↔
    ∀ r : cover.I₀,
      D.parameter p r ≫
          ((chartParameterEndpoint D E shape a α ha W ranks p r).onSort sourceSort).hom =
        E.originalParameterNamedLocalTarget p' (comparedParameterPosition (P := P) (Q := Q) p targetVertex (a sourceVertex)) nameEq r := by
  refine (D.originalNamedParameterComparison_iff_local E p p' targetVertex (a sourceVertex) nameEq
    (wholeParameterEndpoint D E shape a α ha W p)).trans ?_
  apply forall_congr'
  intro r
  rw [chartParameterEndpoint_eq_readout D E shape a α ha q W ranks p r]

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
