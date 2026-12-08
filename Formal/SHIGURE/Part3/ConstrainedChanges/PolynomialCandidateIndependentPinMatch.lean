import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedDiagram

/-! # Matched original independent pin data -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (B : IndependentMarkedDiagram Q T)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))

/-- A matched original pin keeps the full arity and sort of its original
source and target maps. Distinct names may specify the same sort. -/
structure IndependentOriginalPinMatch where
  vertex : P.shape.Vertex
  sort : (P.signature vertex).SortType
  arity : ℕ
  source : Marked.freeModuleSheaf T.left arity ⟶ (A.model vertex).str.carrier sort
  target : Marked.freeModuleSheaf T.left arity ⟶ (B.model (ρ.obj vertex)).str.carrier ((a vertex).onSort sort)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
