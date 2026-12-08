import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeHomAtlas
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalGlobalComparisons

/-! # The existing whole Execution Hom equivalence on independent atlases -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) (B : IndependentMarkedDiagram Q T)
    (cover : FppfCover.{u,v} T.left)
    (la : A.OriginalRelations) (lb : B.OriginalRelations)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (hTarget : P.shape.RespectsRelations
      (Paths.lift (ρ ⋙q (B.actualHomAtlas cover).descendedEdges (B.actualHomAtlas_laws cover lb))))
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)))

/-- Every actual compatible local comparison on one common cover gives a
whole comparison of the two independent diagram atlases. The existing
Execution Hom equivalence preserves the same shape, theories and all
mixed generator maps in both directions. -/
noncomputable def independentWholeHomAtlasEquiv :=
  PolynomialCandidateLocalGlobalHom.wholeHomDescentEquiv (A.actualHomAtlas cover) (B.actualHomAtlas cover)
    ρ (A.actualHomAtlas_laws cover la) (B.actualHomAtlas_laws cover lb) hTarget a α ha q

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
