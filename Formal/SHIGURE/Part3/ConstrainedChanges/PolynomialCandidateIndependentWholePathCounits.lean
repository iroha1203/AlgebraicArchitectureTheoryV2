import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeGeneratorRecovery

/-! # The original quiver comparison with typed endpoints and components -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (cover : FppfCover.{u,v} T.left) (law : A.OriginalRelations)

/-- The actual native C2 vertex component, with its original bounded
endpoints and identity theory map. -/
noncomputable def actualHomAtlas_vertexIso (z : P.shape.Vertex) :=
  boundedNativeCounit (U := polynomialCandidateVertexTheory P z) (A.actualHomAtlas_modelIso cover z)

/-- The original actual generator square, in the exact native type
already established by C2. -/
theorem actualHomAtlas_vertexIso_naturality {v w : P.shape.Vertex} (f : v ⟶ w) :
    type_of% (A.actualHomAtlas_generatorSquare cover law ⟨v, w, f⟩) :=
  A.actualHomAtlas_generatorSquare cover law ⟨v, w, f⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
