import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackGeneratorSquare

/-! # Original polynomial diagram comparisons on the actual cover -/

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- The original whole generator comparisons extend to every finite path
with the same original comparison at each endpoint. -/
def chartPathRecovery (r : cover.I₀) :
    realizedPaths P (D.chartNativeData r) ⋙ nativePolynomialPullback (cover.X r).toSpecΓ ≅
      D.localDiagram.localPaths r :=
  nativePathsRecoveryOfFormula (Y := cover.X r)
    (realizedEdges P (D.chartNativeData r)) (D.localDiagram.localEdges r)
    (nativePolynomialPullback (cover.X r).toSpecΓ) (D.chartVertexIso r)
    (fun {a b} f => D.chartGeneratorRecovery r ⟨a, b, f⟩)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

end

end

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- Each original local candidate point supplies the affine path relations
through its own independently evaluated typed relation equations. -/
private theorem chartAffine_respectsRelations (r : cover.I₀) :
    P.shape.RespectsRelations (realizedPaths P (D.chartNativeData r)) := by
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  exact realizedPaths_relations P (P.chartPointCandidateEquiv (D.point r)).toSemantic

/-- The actual local path action satisfies every original named relation
by the original point equations and the whole path comparison. This is
the relation field of the generated local diagram's descent laws. -/
theorem localPaths_respectsRelations (r : cover.I₀) :
    P.shape.RespectsRelations (D.localDiagram.localPaths r) := by
  intro relation
  let α := D.chartPathRecovery r
  let L := nativePolynomialPullback (cover.X r).toSpecΓ
  apply (cancel_epi (α.hom.app (P.shape.source relation))).1
  calc
    _ = L.map ((realizedPaths P (D.chartNativeData r)).map (P.shape.left relation)) ≫
        α.hom.app (P.shape.target relation) :=
      (α.hom.naturality (P.shape.left relation)).symm
    _ = L.map ((realizedPaths P (D.chartNativeData r)).map (P.shape.right relation)) ≫
        α.hom.app (P.shape.target relation) :=
      congrArg (fun f => L.map f ≫ α.hom.app (P.shape.target relation))
        (D.chartAffine_respectsRelations r relation)
    _ = _ := α.hom.naturality (P.shape.right relation)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

end

end
