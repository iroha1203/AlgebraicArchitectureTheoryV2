import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapAffineSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapRawFreeSquare

/-! # Affine mixed generator square in free coordinates on the overlap -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {Y : Scheme.{u}} [Algebra k Γ(Y, ⊤)]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R)) (y : P.chart.Point (R := S))
  (f : R →ₐ[k] Γ(Y, ⊤)) (g : S →ₐ[k] Γ(Y, ⊤))
  (c : WholeDiagramMatrixComparison
    ((P.chartPointCandidateEquiv x).mapCoefficients f).toSemantic
    ((P.chartPointCandidateEquiv y).mapCoefficients g).toSemantic)

/-- In the canonical pulled affine frames, the original endpoint is the
free-sheaf automorphism of the original GL normalized through Γ(Spec Γ(Y)). -/
theorem affineEndpoint_framed (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    (affinePulledFrame P x f v s).hom ≫ ((affineEndpoint P x y f g c v).onSort s).hom ≫
        (affinePulledFrame P y g v s).inv =
      (polynomialBasisSheafAutomorphismMulEquiv (Spec (.of Γ(Y, ⊤))) (P.rank v)
        (PolynomialBasisFamily.mapRing
          (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom
          (c.matrices v)) s).hom := by
  rw [affineEndpoint_onSort P x y f g c v]
  change (affinePulledFrame P x f v s).hom ≫
      ((affinePulledFrame P x f v s).symm ≪≫
        polynomialBasisSheafAutomorphismMulEquiv (Spec (.of Γ(Y, ⊤))) (P.rank v)
          (PolynomialBasisFamily.mapRing
            (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom
            (c.matrices v)) s ≪≫ affinePulledFrame P y g v s).hom ≫
      (affinePulledFrame P y g v s).inv = _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The Γ–Spec pullback of the normalized original H square on the affine
overlap, with the original Γ-valued GL still present at both ends. -/
theorem affineOverlapFreeSquare (e : P.shape.Edge) (s : (P.signature e.1).SortType) :
    canonicalFreePull Y.toSpecΓ (P.rank e.1 s) (P.rank e.2.1 ((P.interpretation e).onSort s))
      ((affinePulledFrame P x f e.1 s).hom ≫ (affinePulledEdge P x f e).onSort s ≫
        (affinePulledFrame P x f e.2.1 ((P.interpretation e).onSort s)).inv) ≫
      (polynomialBasisSheafAutomorphismMulEquiv Y (P.rank e.2.1)
        (c.matrices e.2.1) ((P.interpretation e).onSort s)).hom =
    (polynomialBasisSheafAutomorphismMulEquiv Y (P.rank e.1) (c.matrices e.1) s).hom ≫
      canonicalFreePull Y.toSpecΓ (P.rank e.1 s) (P.rank e.2.1 ((P.interpretation e).onSort s))
        ((affinePulledFrame P y g e.1 s).hom ≫ (affinePulledEdge P y g e).onSort s ≫
          (affinePulledFrame P y g e.2.1 ((P.interpretation e).onSort s)).inv) := by
  let t := (P.interpretation e).onSort s
  have normalized := (rawFrameSquare_iff
    (affinePulledFrame P x f e.1 s) (affinePulledFrame P x f e.2.1 t)
    (affinePulledFrame P y g e.1 s) (affinePulledFrame P y g e.2.1 t)
    ((affinePulledEdge P x f e).onSort s) ((affinePulledEdge P y g e).onSort s)
    ((affineEndpoint P x y f g c e.1).onSort s).hom
    ((affineEndpoint P x y f g c e.2.1).onSort t).hom).1
      (affineOverlapEdge_square P x y f g c e s)
  rw [affineEndpoint_framed P x y f g c e.1 s, affineEndpoint_framed P x y f g c e.2.1 t]
    at normalized
  have pulled := congrArg (canonicalFreePull Y.toSpecΓ (P.rank e.1 s) (P.rank e.2.1 t)) normalized
  rw [canonicalFreePull_comp, canonicalFreePull_comp,
    canonicalFreePull_specGL (P.rank e.1) (c.matrices e.1) s,
    canonicalFreePull_specGL (P.rank e.2.1) (c.matrices e.2.1) t] at pulled
  exact pulled

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
