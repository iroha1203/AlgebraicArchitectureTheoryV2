import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedWholeMatrixHom

/-! # Restriction of whole chart-matrix comparisons -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateCommonRefinement PolynomialCandidateRefinedEndpointGL
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL P T C) (F : RawPairwiseGL Q T E)
    (shape : P.shape = Q.shape)

/-- Identify the target vertex by shape equality to read back the Theorem 8.6 matrix on a common
chart. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

local notation "R" => PolynomialCandidateCommonRefinement.cover C E
local notation "source" => refinedSourceFrame (E := E) D
local notation "target" => refinedTargetFrame (C := C) F shape a ranks

/-- Restriction of the evaluated whole comparison recovers the actual
input GL at each named vertex of the selected common chart. -/
theorem refinedWholeMatrixHomEquiv_vertex_restrict
    (G : RefinedWholeMatrixGL D F shape a α ha q ranks) (z : P.shape.Vertex) (r : (R).I₀) :
    (PolynomialCandidateGlobalHom.readEndpoint D.localDiagram F.localDiagram (comparisonQuiver shape)
      D.originalPointLocalLaws F.originalPointLocalLaws
      (polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram F.originalPointLocalLaws)
      a α ha ((refinedWholeMatrixHomEquiv D F shape a α ha q ranks) G) z).pullback ((R).f r) =
      ((G.val z).val r).evaluate :=
  refinedWholeHomEquiv_vertex_restrict D F shape a α ha q ranks
    ((wholeMatrixEquiv D F shape a α ha q ranks) G) z r

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
