import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeExecutionIso

/-! # The original theory indices of the actual wholesale C2 comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (cover : FppfCover.{u,v} T.left) (law : A.OriginalRelations)

/-- The original source counit has identity theory component. -/
theorem actualHomAtlas_executionIso_base_hom (z : P.shape.Vertex) :
    ((A.actualHomAtlas_executionIso cover law).hom.app
      ((Quotient.functor P.shape.NamedRelation).obj z)).base = 𝟙 _ := by
  change ((A.actualHomAtlas_pathsIso cover law).app z).hom.base = 𝟙 _
  have base : (A.actualHomAtlas_vertexIso cover z).hom.base = 𝟙 _ := rfl
  simpa only [A.actualHomAtlas_pathsIso_app cover law z] using base

/-- The theory component of the actual inverse is the same identity. -/
theorem actualHomAtlas_executionIso_base_inv (z : P.shape.Vertex) :
    ((A.actualHomAtlas_executionIso cover law).inv.app
      ((Quotient.functor P.shape.NamedRelation).obj z)).base = 𝟙 _ := by
  change ((A.actualHomAtlas_pathsIso cover law).app z).inv.base = 𝟙 _
  have base : (A.actualHomAtlas_vertexIso cover z).inv.base = 𝟙 _ := rfl
  simpa only [A.actualHomAtlas_pathsIso_app cover law z] using base

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
