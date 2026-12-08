import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholePathGeneratorSquare

/-! # Actual counits on the original free path category -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (cover : FppfCover.{u,v} T.left) (law : A.OriginalRelations)

/-- The actual C2 comparison on every original path, retaining the same
native vertex components used in each original generator square. -/
noncomputable def actualHomAtlas_pathsIso :
    (A.actualHomAtlas cover).descendedPaths (A.actualHomAtlas_laws cover law) ≅ Paths.lift A.originalEdges :=
  Paths.liftNatIso
    (F := (A.actualHomAtlas cover).descendedPaths (A.actualHomAtlas_laws cover law))
    (G := Paths.lift A.originalEdges) (A.actualHomAtlas_vertexIso cover)
    (fun {z w} f => A.actualHomAtlas_pathGeneratorSquare cover law (z := z) (w := w) f)

/-- The path comparison has exactly the actual original C2 counits. -/
theorem actualHomAtlas_pathsIso_app (z : P.shape.Vertex) :
    (A.actualHomAtlas_pathsIso cover law).app z = A.actualHomAtlas_vertexIso cover z := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
