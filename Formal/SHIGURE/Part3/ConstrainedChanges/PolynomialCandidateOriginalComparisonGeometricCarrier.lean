import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointGlobalRecovery

/-! # The original carrier transition at the two geometric projections -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- Evaluate fppf carrier descent for an equational theory at the two overlap projections of
Proposition 7.9. -/
private theorem carrierDescent_geometric {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
    (r l : cover.I₀) (s : sig.SortType) :
    ((polynomialCarrierDescentData (equationTheory E) rank d cover D s).hom
      (pullback.fst (cover.f r) (cover.f l) ≫ cover.f r)
      (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
      rfl (pullback.condition (f := cover.f r) (g := cover.f l)).symm).hom =
    (descentOverlapIso D r l).hom.onSort s :=
  polynomialCarrierDescentData_hom (equationTheory E) rank d cover D
    (pullback.fst (cover.f r) (cover.f l) ≫ cover.f r)
    (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
    rfl (pullback.condition (f := cover.f r) (g := cover.f l)).symm s

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover)

/-- Evaluating the actual carrier datum at the geometric projections returns
the original overlap arrow, on each original sort. -/
theorem originalGeometricCarrierTransition (r l : cover.I₀)
    (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    ((polynomialCarrierDescentData (P.theory v) (P.rank v) (P.degree v).toSheaf
      cover (D.vertexData v) s).hom (pullback.fst (cover.f r) (cover.f l) ≫ cover.f r)
      (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
      rfl (pullback.condition (f := cover.f r) (g := cover.f l)).symm).hom =
    (D.overlap r l v).hom.onSort s :=
  (carrierDescent_geometric (P.equation v) (P.rank v) (P.degree v).toSheaf
    cover (D.vertexData v) r l s).trans
    (congrArg (fun e => e.hom.onSort s) (D.originalGeometricTransition r l v))

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
