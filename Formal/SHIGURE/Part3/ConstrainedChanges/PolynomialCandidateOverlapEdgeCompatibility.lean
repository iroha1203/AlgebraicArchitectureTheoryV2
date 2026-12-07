import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapActualGeometricSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapTestCarrierTransition
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapModulePullbackSquare

/-! # Raw candidate mixed changes satisfy original arbitrary-test descent -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- Each original mixed generator satisfies the descent square on every
test of the original cover. This is the edge field of its local descent laws. -/
theorem edgeCompatible (e : P.shape.Edge) :
    PolynomialMixedCompatible (P.equation e.1) (P.equation e.2.1)
      (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf
      cover (D.vertexData e.1) (D.vertexData e.2.1) (P.interpretation e) (D.edge e) := by
  intro s Y q r l a b ha hb
  rw [D.testCarrierTransition q a b ha hb e.1 s,
    D.testCarrierTransition q a b ha hb e.2.1 ((P.interpretation e).onSort s)]
  exact modulePullbackSquare_along
    (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
    (pullback.lift a b (ha.trans hb.symm)) a b (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    ((D.edge e r).onSort s) ((D.edge e l).onSort s)
    ((D.overlap r l e.1).hom.onSort s) ((D.overlap r l e.2.1).hom.onSort ((P.interpretation e).onSort s))
    (D.geometricOverlapEdge_square r l e s)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
