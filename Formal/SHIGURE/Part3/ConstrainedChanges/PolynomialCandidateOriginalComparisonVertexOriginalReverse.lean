import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertexAffineReverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertexBasis

/-! # Original full GL for every actual local endpoint

## Implementation notes

Theorem 8.6 compares the original coefficient models of the charts. The
chosen frames identify these models with the reconstructed affine models.
Transporting the affine preservation proof along these identifications
retains the same GL entries and all original primitive operations.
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

local notation "srcModel" => Realization.model (D.chartNativeData r) z
local notation "dstModel" => Realization.model (E.chartNativeData r) w
local notation "af" => Realization.frame (D.chartNativeData r) z
local notation "bf" => Realization.frame (E.chartNativeData r) w

variable (c : SheafPolynomialEndpointIso a (D.model r z) (E.model r w))

local notation "affineEndpoint" => D.affineChartVertexOfActual E r z w a ranks c

/-- Recover the original preserving GL from the actual cover member
endpoint, using the two original chart coefficient models. -/
def chartVertexOfActual : ChartVertexGL D E r z w a ranks :=
  specVertexBasisAfterReadout (R := Γ(cover.X r, ⊤)) (S := P.theory z) (U := Q.theory w)
    (m := P.rank z) (n := Q.rank w) (P.degree z) (Q.degree w) srcModel dstModel af bf a ranks
    (A₀ := (D.chartNativeData r).models z) (B₀ := (E.chartNativeData r).models w)
    (D.chartNativeModel_recovers r z) (E.chartNativeModel_recovers r w) affineEndpoint

/-- The recovered GL consists of the original entire matrix family,
including its inverse, in the same original two frames. -/
theorem chartVertexOfActual_matrices :
    (D.chartVertexOfActual E r z w a ranks c).matrices = D.chartVertexReadGL E r z w a ranks c := by
  have read := specVertexBasisAfterReadout_matrices (R := Γ(cover.X r, ⊤))
    (S := P.theory z) (U := Q.theory w) (m := P.rank z) (n := Q.rank w)
    (P.degree z) (Q.degree w) srcModel dstModel af bf a ranks
    (A₀ := (D.chartNativeData r).models z) (B₀ := (E.chartNativeData r).models w)
    (D.chartNativeModel_recovers r z) (E.chartNativeModel_recovers r w) affineEndpoint
  let classifier := specFreeChartCarrierIsoBasisEquiv (P.rank z) (srcModel).str.carrier
    (fun s => (dstModel).str.carrier (a.onSort s)) af
    (PolynomialCandidateChartEndpoints.targetFrame (e := Q.degree w) (B := dstModel)
      (target := bf) (a := a) (ranks := ranks))
  exact read.trans (classifier.apply_symm_apply (D.chartVertexReadGL E r z w a ranks c))

/-- Original preserving GL families and actual independent local endpoints
are equivalent. Both inverses retain the original rank correspondence
and the entire family of carrier maps. -/
def chartVertexActualEquiv :
    ChartVertexGL D E r z w a ranks ≃ SheafPolynomialEndpointIso a (D.model r z) (E.model r w) where
  toFun := D.chartVertexEndpoint E r z w a ranks
  invFun := D.chartVertexOfActual E r z w a ranks
  left_inv M := ModelBasisComparison.ext
    ((D.chartVertexOfActual_matrices E r z w a ranks (D.chartVertexEndpoint E r z w a ranks M)).trans
      (D.chartVertexReadGL_extend E r z w a ranks M))
  right_inv h :=
    D.chartVertexEndpoint_eq_of_readGL E r z w a ranks (D.chartVertexOfActual E r z w a ranks h) h
      (D.chartVertexOfActual_matrices E r z w a ranks h)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
