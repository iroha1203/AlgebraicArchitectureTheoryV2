import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonLocal
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonShape
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalLaws

/-! # Whole Execution comparison from original chart GLs -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((PolynomialCandidateCommonShape.quiverOfEq shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((PolynomialCandidateCommonShape.quiverOfEq shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (PolynomialCandidateCommonShape.quiverOfEq shape) e)))

local notation "lawD" => D.originalPointLocalLaws
local notation "lawE" => E.originalPointLocalLaws
local notation "targetRelations" =>
  polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram lawE

/-- The compatible local comparison and the whole comparison are inverse
on these actual original descended diagrams. The common shape supplies the
target relations from the original target local laws. -/
def originalChartWholeHomEquiv :=
  PolynomialCandidateLocalGlobalHom.wholeHomDescentEquiv
    D.localDiagram E.localDiagram (PolynomialCandidateCommonShape.quiverOfEq shape) lawD lawE targetRelations a α ha q

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
