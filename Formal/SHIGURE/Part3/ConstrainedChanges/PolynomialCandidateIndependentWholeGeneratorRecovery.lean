import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverC2MixedRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverNativeCounit

/-! # The original global generator is recovered through the two actual C2 counits -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations
open SemanticChanges

/-- For Theorem 8.6, turn conjugacy by the two model isomorphisms into the generator square for
boundedNativeCounit. -/
private theorem boundedNativeCounit_square_of_eq {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    {M M' : SheafPolynomialModel X S.obj m d} {N N' : SheafPolynomialModel X T.obj n e}
    (i : Interpretation S.obj T.obj) (c : M ≅ M') (d' : N ≅ N')
    (H : SheafPolynomialChange i M N) (K : SheafPolynomialChange i M' N')
    (h : H = SheafPolynomialChange.conjugateByModelIso c d' K) :
    nativeWholeRecoveryFormula
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i M N H)
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i M' N' K)
      (boundedNativeCounit (U := S) c) (boundedNativeCounit (U := T) d') := by
  cases h
  exact boundedNativeCounit_square i c d' K

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (cover : FppfCover.{u,v} T.left) (law : A.OriginalRelations)

/-- On every original vertex, use the same C2 counit that recovers its
actual affine restrictions. -/
noncomputable def actualHomAtlas_modelIso (z : P.shape.Vertex) :
    (A.actualHomAtlas cover).descendedModel z ≅ A.model z :=
  actualC2Counit (P.equation z) (P.rank z) (P.degree z).toSheaf cover (A.model z)

/-- Original generator maps on the effective models agree with the
independent original mixed H through those same counits. -/
theorem actualHomAtlas_edge_conjugate (e : P.shape.Edge) :
    (A.actualHomAtlas cover).descendedChange (A.actualHomAtlas_laws cover law) e =
      SheafPolynomialChange.conjugateByModelIso
        (A.actualHomAtlas_modelIso cover e.1) (A.actualHomAtlas_modelIso cover e.2.1) (A.edge e) :=
  actualC2MixedRecovery (P.equation e.1) (P.equation e.2.1) (P.rank e.1) (P.rank e.2.1)
    (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf cover
    (A.model e.1) (A.model e.2.1) (P.interpretation e) (A.edge e)
    ((A.actualHomAtlas_laws cover law).edge e)

/-- The same actual counits commute with the original generator in the
native total category. -/
theorem actualHomAtlas_generatorSquare (e : P.shape.Edge) :
    nativeWholeRecoveryFormula
      (((A.actualHomAtlas cover).descendedEdges (A.actualHomAtlas_laws cover law)).map e.2.2)
      (A.originalEdges.map e.2.2)
      (boundedNativeCounit (U := polynomialCandidateVertexTheory P e.1) (A.actualHomAtlas_modelIso cover e.1))
      (boundedNativeCounit (U := polynomialCandidateVertexTheory P e.2.1) (A.actualHomAtlas_modelIso cover e.2.1)) :=
  boundedNativeCounit_square_of_eq (S := polynomialCandidateVertexTheory P e.1)
    (T := polynomialCandidateVertexTheory P e.2.1) (P.interpretation e)
    (A.actualHomAtlas_modelIso cover e.1) (A.actualHomAtlas_modelIso cover e.2.1)
    ((A.actualHomAtlas cover).descendedChange (A.actualHomAtlas_laws cover law) e) (A.edge e)
    (A.actualHomAtlas_edge_conjugate cover law e)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
