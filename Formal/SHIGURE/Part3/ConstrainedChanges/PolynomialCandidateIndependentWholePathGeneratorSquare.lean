import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholePathCounits

/-! # A native generator square with the actual lifted paths as endpoints -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (cover : FppfCover.{u,v} T.left) (law : A.OriginalRelations)

/-- Given the path relations, reduce a lifted generator to its descended edge for the counit square
of Theorem 8.6. -/
private theorem sourcePath_generator {z w : P.shape.Vertex} (f : z ⟶ w) :
    ((A.actualHomAtlas cover).descendedPaths (A.actualHomAtlas_laws cover law)).map f.toPath =
      ((A.actualHomAtlas cover).descendedEdges (A.actualHomAtlas_laws cover law)).map f :=
  Paths.lift_toPath ((A.actualHomAtlas cover).descendedEdges (A.actualHomAtlas_laws cover law)) f

/-- The original vertex counits commute with the actual lifted image of
each original generator, in the exact original path functor types. -/
theorem actualHomAtlas_pathGeneratorSquare {z w : P.shape.Vertex} (f : z ⟶ w) :
    nativeWholeRecoveryFormula
      (((A.actualHomAtlas cover).descendedPaths (A.actualHomAtlas_laws cover law)).map f.toPath)
      ((Paths.lift A.originalEdges).map f.toPath)
      (A.actualHomAtlas_vertexIso cover z) (A.actualHomAtlas_vertexIso cover w) := by
  rw [A.sourcePath_generator cover law f, Paths.lift_toPath]
  exact A.actualHomAtlas_vertexIso_naturality cover law f

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
