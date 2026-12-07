import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels

/-! # The original affine diagrams' generator action -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal

variable {k R : Type u} [CommRing k] [CommRing R]
  (P : PolynomialDiagramSpec k) (D : NaturalDiagramData P R)

/-- Definition 8.5's actual affine generator action, on the independently
reconstructed models and original mixed H. -/
def realizedEdges : P.shape.Vertex ⥤q
    TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R))) where
  obj v := ⟨polynomialCandidateVertexTheory P v,
    LocallyFreePolynomialModels.ofBounded (Realization.model D v)⟩
  map e := boundedSheafPolynomialPrimitiveEdge
    (S := polynomialCandidateVertexTheory P _) (T := polynomialCandidateVertexTheory P _)
    (P.interpretation ⟨_, _, e⟩) (Realization.model D _) (Realization.model D _)
    (Realization.edge D ⟨_, _, e⟩)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
