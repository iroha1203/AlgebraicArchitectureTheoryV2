import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonGammaPreserves
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertexInverse

/-! # The affine original comparison obtained from an actual local endpoint

## Implementation notes

Theorem 8.6 starts with the original free carrier on each cover member.
The Γ–Spec comparison transports the framed maps between the chart scheme
and its affine coefficient model. The affine calculation constructs the
candidate maps. Reflection of the operation and quantity residuals proves
preservation on the affine model for every original cover member.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal
open PolynomialIndexedEndpointMatrices

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (r : cover.I₀) (z : P.shape.Vertex) (w : Q.shape.Vertex)
    (a : Interpretation (P.theory z) (Q.theory w))
    (ranks : ∀ s, Q.rank w (a.onSort s) = P.rank z s)
    (c : SheafPolynomialEndpointIso a (D.model r z) (E.model r w))

local notation "srcModel" => Realization.model (D.chartNativeData r) z
local notation "dstModel" => Realization.model (E.chartNativeData r) w
local notation "af" => Realization.frame (D.chartNativeData r) z
local notation "bf" => Realization.frame (E.chartNativeData r) w

/-- Read the affine raw carrier isomorphisms using the same original full
GL, rank correspondence and Γ–Spec normalization. -/
def chartVertexAffineReadCarriers :
    ∀ s, (srcModel).str.carrier s ≅ (dstModel).str.carrier (a.onSort s) :=
  (specFreeChartCarrierIsoBasisEquiv (P.rank z) (srcModel).str.carrier
    (fun s => (dstModel).str.carrier (a.onSort s)) af
    (PolynomialCandidateChartEndpoints.targetFrame (e := Q.degree w) (B := dstModel)
      (target := bf) (a := a) (ranks := ranks))).symm (D.chartVertexReadGL E r z w a ranks c)

/-- The affine raw comparison recovers the original actual module map
on an arbitrary cover member. -/
theorem chartVertexAffineReadCarriers_pullback (s : (P.signature z).SortType) :
    (Scheme.Modules.pullback (cover.X r).toSpecΓ).map
      ((D.chartVertexAffineReadCarriers E r z w a ranks c s).hom) = (c.onSort s).hom := by
  have read := specFramedGL_pullGamma (P.rank z) (srcModel).str.carrier
    (fun t => (dstModel).str.carrier (a.onSort t)) af
    (PolynomialCandidateChartEndpoints.targetFrame (e := Q.degree w) (B := dstModel)
      (target := bf) (a := a) (ranks := ranks)) (D.chartVertexReadGL E r z w a ranks c) s
  exact read.trans (congrArg (fun carriers => (carriers s).hom)
    (D.chartVertexReadGL_carriers E r z w a ranks c))

/-- All translated primitive conditions for the recovered affine maps are
forced by the original actual cover-member endpoint. -/
def affineChartVertexOfActual : SheafPolynomialEndpointIso a srcModel dstModel where
  onSort := D.chartVertexAffineReadCarriers E r z w a ranks c
  preserves := by
    apply originalPreserves_of_toSpecΓ (P.degree z) (Q.degree w) srcModel dstModel af bf a
    have same : (fun s => (Scheme.Modules.pullback (cover.X r).toSpecΓ).map
          (D.chartVertexAffineReadCarriers E r z w a ranks c s).hom) =
        (fun s => (c.onSort s).hom) :=
      funext (D.chartVertexAffineReadCarriers_pullback E r z w a ranks c)
    exact same.symm ▸ c.preserves

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
