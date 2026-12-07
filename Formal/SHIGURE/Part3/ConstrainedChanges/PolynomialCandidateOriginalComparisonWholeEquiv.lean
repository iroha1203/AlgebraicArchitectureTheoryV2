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

/-- Compatible local comparisons and whole comparisons are inverse on the original
descended diagrams. Definition 8.5 supplies the common shape, the vertex theory
isomorphisms `α`, and their squares `q` on the original generators. The term
`a` is an interpretation representing each chosen `α.hom`, as recorded by `ha`.
The laws `lawD` and `lawE` come from each original point and its transitions via
`originalPointLocalLaws`. The common shape and `lawE` give the target
relations used by Theorem 8.6 via `polynomialCandidateTargetRelations_of_commonShape`. -/
def originalChartWholeHomEquiv :=
  PolynomialCandidateLocalGlobalHom.wholeHomDescentEquiv
    D.localDiagram E.localDiagram (PolynomialCandidateCommonShape.quiverOfEq shape) lawD lawE targetRelations a α ha q

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
