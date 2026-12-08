import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore

/-! # The independent original action on the finite presentation -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)

/-- The original independent bounded model at each vertex is placed in the
native category with its prescribed theory. -/
noncomputable def originalVertex (z : P.shape.Vertex) :
    TotalCategory (sheafPolynomialDiagramSemantics T.left) :=
  ⟨polynomialCandidateVertexTheory P z,
    LocallyFreePolynomialModels.ofBounded (T := (polynomialCandidateVertexTheory P z).obj) (A.model z)⟩

/-- The original independent generators enter the native category as their
actual mixed arrows along the original translations. -/
noncomputable def originalEdges :
    P.shape.Vertex ⥤q TotalCategory (sheafPolynomialDiagramSemantics T.left) where
  obj := A.originalVertex
  map {z w} f := boundedSheafPolynomialPrimitiveEdge (X := T.left)
    (S := polynomialCandidateVertexTheory P z) (T := polynomialCandidateVertexTheory P w)
    (m := P.rank z) (n := P.rank w) (d := (P.degree z).toSheaf) (e := (P.degree w).toSheaf)
    (P.interpretation ⟨z, w, f⟩) (A.model z) (A.model w) (A.edge ⟨z, w, f⟩)

/-- The native edge reads the whole independently specified original H. -/
theorem originalEdges_raw (e : P.shape.Edge) :
    (LocallyFreePolynomialModels.boundedChangeHomEquiv (P.interpretation e)
      (A.model e.1) (A.model e.2.1)).symm ((A.originalEdges).map e.2.2).fiber = A.edge e :=
  boundedSheafPolynomialPrimitiveEdge_raw_recovery (X := T.left)
    (S := polynomialCandidateVertexTheory P e.1) (T := polynomialCandidateVertexTheory P e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (d := (P.degree e.1).toSheaf) (e := (P.degree e.2.1).toSheaf)
    (P.interpretation e) (A.model e.1) (A.model e.2.1) (A.edge e)

/-- The only relation input is equality of the two original finite named
paths under the independent native action. -/
abbrev OriginalRelations := P.shape.RespectsRelations (Paths.lift A.originalEdges)

/-- The lawful original action determines a functor on the original
Execution quotient directly from the independent original models and edges. -/
noncomputable def originalExecution (law : A.OriginalRelations) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics T.left) :=
  P.shape.descend (Paths.lift A.originalEdges) law

/-- The original Execution retains the prescribed value on every original
path, including the identities and the two arrows of a variable fixed mark. -/
theorem originalExecution_path (law : A.OriginalRelations) {z w : P.shape.Vertex} (p : Quiver.Path z w) :
    (A.originalExecution law).map ((Quotient.functor P.shape.NamedRelation).map p) =
      (Paths.lift A.originalEdges).map p :=
  P.shape.descend_map_path (Paths.lift A.originalEdges) law p

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
