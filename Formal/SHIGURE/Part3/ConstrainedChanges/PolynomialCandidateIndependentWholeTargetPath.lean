import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholePathRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePathComparisonReindex

/-! # Restrict the existing actual C2 path comparison along the given index -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (B : IndependentMarkedDiagram Q T)
    (cover : FppfCover.{u,v} T.left) (law : B.OriginalRelations)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)

/-- The whole target path comparison is the restriction of the exact
original C2 comparison, along the same map of original generators. -/
noncomputable def actualRestrictedPathsIso :=
  reindexPathIso ρ ((B.actualHomAtlas cover).descendedEdges (B.actualHomAtlas_laws cover law))
    B.originalEdges (B.actualHomAtlas_pathsIso cover law)

/-- The restricted comparison retains the actual counit at the image vertex. -/
theorem actualRestrictedPathsIso_app (z : P.shape.Vertex) :
    (actualRestrictedPathsIso B cover law ρ).app z = B.actualHomAtlas_vertexIso cover (ρ.obj z) :=
  B.actualHomAtlas_pathsIso_app cover law (ρ.obj z)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
