import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapAffineEdge
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapRawFreeSquare

/-! # The original mixed H in the actual double-overlap frames -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {X Y : Scheme.{u}} [Algebra k Γ(Y, ⊤)]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R))
  (f : R →ₐ[k] Γ(Y, ⊤))

/-- For the original mixed H, the actual two local-chart pullbacks and the
actual two Γ–Spec pullbacks have the same normalized rectangular map. -/
theorem framedEdgeViaAffine (u : X ⟶ Spec (.of R)) (v : Y ⟶ X)
    (same : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.toRingHom) = v ≫ u)
    (e : P.shape.Edge) (s : (P.signature e.1).SortType) :
    let A := Realization.model (native P x) e.1
    let B := Realization.model (native P x) e.2.1
    let H := Realization.edge (native P x) e
    let t := (P.interpretation e).onSort s
    (canonicalPulledFrame (P.rank e.1) (A.pullback u).str.carrier
        (canonicalPulledFrame (P.rank e.1) A.str.carrier (Realization.frame (native P x) e.1) u) v s).hom ≫
        ((H.pullback u).pullback v).onSort s ≫
        (canonicalPulledFrame (P.rank e.2.1) (B.pullback u).str.carrier
          (canonicalPulledFrame (P.rank e.2.1) B.str.carrier (Realization.frame (native P x) e.2.1) u) v t).inv =
      canonicalFreePull Y.toSpecΓ (P.rank e.1 s) (P.rank e.2.1 t)
        ((affinePulledFrame P x f e.1 s).hom ≫ (affinePulledEdge P x f e).onSort s ≫
          (affinePulledFrame P x f e.2.1 t).inv) := by
  let A := Realization.model (native P x) e.1
  let B := Realization.model (native P x) e.2.1
  let a := Realization.frame (native P x) e.1
  let b := Realization.frame (native P x) e.2.1
  let H := Realization.edge (native P x) e
  let t := (P.interpretation e).onSort s
  have localPull := framedPullbackComposite (P.rank e.1) (P.rank e.2.1)
    A.str.carrier B.str.carrier a b u v rfl s t (H.onSort s)
  have affinePull := framedPullbackComposite (P.rank e.1) (P.rank e.2.1)
    A.str.carrier B.str.carrier a b (Spec.map (CommRingCat.ofHom f.toRingHom)) Y.toSpecΓ
    same s t (H.onSort s)
  have free := framedPullbackMap (P.rank e.1) (P.rank e.2.1)
    (affinePulledModel P x f e.1).str.carrier (affinePulledModel P x f e.2.1).str.carrier
    (affinePulledFrame P x f e.1) (affinePulledFrame P x f e.2.1) Y.toSpecΓ s t
    ((affinePulledEdge P x f e).onSort s)
  exact localPull.trans (affinePull.symm.trans free)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
