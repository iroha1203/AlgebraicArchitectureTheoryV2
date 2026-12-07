import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapAffineEdge
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialLocalFreeCharts

/-! # The original mixed-module square on the overlap spectrum -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R)) (y : P.chart.Point (R := S))
  (f : R →ₐ[k] U) (g : S →ₐ[k] U)
  (c : WholeDiagramMatrixComparison
    ((P.chartPointCandidateEquiv x).mapCoefficients f).toSemantic
    ((P.chartPointCandidateEquiv y).mapCoefficients g).toSemantic)

/-- The existing affine endpoint reads the original forward GL family in
the original canonical pulled frames. -/
theorem affineEndpoint_readout (v : P.shape.Vertex) :
    specFreeChartCarrierNaturalsEquiv (P.rank v) (P.rank v)
      (affinePulledModel P x f v).str.carrier (affinePulledModel P y g v).str.carrier
      (affinePulledFrame P x f v) (affinePulledFrame P y g v) id
      (fun s => ((affineEndpoint P x y f g c v).onSort s).hom) = (c.matrices v).natural := by
  let E := specFreeChartCarrierIsoBasisEquiv (P.rank v)
    (affinePulledModel P x f v).str.carrier (affinePulledModel P y g v).str.carrier
    (affinePulledFrame P x f v) (affinePulledFrame P y g v)
  have endpoint : (affineEndpoint P x y f g c v).onSort = E.symm (c.matrices v) :=
    affineEndpoint_onSort P x y f g c v
  have basis : E (affineEndpoint P x y f g c v).onSort = c.matrices v :=
    (congrArg E endpoint).trans (E.apply_symm_apply _)
  have read := specFreeChartCarrierIsoBasisEquiv_natural (P.rank v)
    (affinePulledModel P x f v).str.carrier (affinePulledModel P y g v).str.carrier
    (affinePulledFrame P x f v) (affinePulledFrame P y g v) (affineEndpoint P x y f g c v).onSort
  exact read.symm.trans (congrArg PolynomialBasisFamily.natural basis)

/-- The original coefficient-changed matrix comparison gives the module
square for the two actual affine pulled rectangular generators. -/
theorem affineOverlapEdge_square (e : P.shape.Edge) (s : (P.signature e.1).SortType) :
    (affinePulledEdge P x f e).onSort s ≫
        ((affineEndpoint P x y f g c e.2.1).onSort ((P.interpretation e).onSort s)).hom =
      ((affineEndpoint P x y f g c e.1).onSort s).hom ≫
        (affinePulledEdge P y g e).onSort s := by
  have square := (polynomialFourFrameSquare_iff (P.rank e.1) (P.rank e.2.1)
    (affinePulledModel P x f e.1).str.carrier (affinePulledModel P y g e.1).str.carrier
    (affinePulledModel P x f e.2.1).str.carrier (affinePulledModel P y g e.2.1).str.carrier
    (affinePulledFrame P x f e.1) (affinePulledFrame P y g e.1)
    (affinePulledFrame P x f e.2.1) (affinePulledFrame P y g e.2.1)
    (P.interpretation e).onSort (affinePulledEdge P x f e).onSort (affinePulledEdge P y g e).onSort
    (fun t => ((affineEndpoint P x y f g c e.1).onSort t).hom)
    (fun t => ((affineEndpoint P x y f g c e.2.1).onSort t).hom)).2 (by
      intro A _ _ t z
      rw [affinePulledEdge_readout P x f e, affinePulledEdge_readout P y g e,
        affineEndpoint_readout P x y f g c e.1, affineEndpoint_readout P x y f g c e.2.1]
      exact (c.square e A t z).symm)
  exact square s

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
