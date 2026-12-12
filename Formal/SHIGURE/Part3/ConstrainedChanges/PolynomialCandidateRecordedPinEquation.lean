import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedWholeComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPinMatch
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedPinMatrix

/-! # Literal matrix tests for every original named column

## Implementation notes

Theorem 8.6 requires all the original equations, even when several
names use the same sort. The comparison family and the pin equation
share the same pair of frames on each common chart.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateGlobalHom
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames PolynomialCandidateCommonRefinement

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (D : MarkedAffineCandidate P T) (F : MarkedAffineCandidate Q T)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (h : OriginalRestrictedRelations F.evaluate.val ρ)
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (targetEdge ρ e)))
    (ranks : ∀ z s, Q.rank (ρ.obj z) ((a z).onSort s) = P.rank z s)

open PolynomialCandidateRefinedEndpointGL

local notation "R" => D.comparisonCover F
local notation "src" => D.sourceFrame F
local notation "dst" => D.targetFrame F ρ a ranks

/-- For Theorem 8.6 the global equation for one name from Definition 8.5
is equivalent to the rectangular equations for the very same GLs. -/
theorem pinEquation_iff
    (pin : IndependentOriginalPinMatch D.evaluate.val F.evaluate.val ρ a)
    (G : D.DiagramMatrices F ρ a α ha q ranks) :
    pin.source ≫ ((readIndependentEndpoint D.evaluate.val F.evaluate.val D.evaluate.property ρ h a α ha
      (D.wholeComparisonEquiv F ρ h a α ha q ranks G) pin.vertex).onSort pin.sort).hom = pin.target ↔
    ∀ r, PinMatrixSquare R (fun i => src pin.vertex i pin.sort) (fun i => dst pin.vertex i pin.sort)
      pin.source pin.target r (((G.val pin.vertex).val r).matrices pin.sort) := by
  let c := readIndependentEndpoint D.evaluate.val F.evaluate.val D.evaluate.property ρ h a α ha
    (D.wholeComparisonEquiv F ρ h a α ha q ranks G) pin.vertex
  let f := (c.onSort pin.sort).hom
  have readout (r : (R).I₀) :
      (Scheme.Modules.pullback ((R).f r)).map f =
      (frameGL (src pin.vertex r pin.sort) (dst pin.vertex r pin.sort)
        (((G.val pin.vertex).val r).matrices pin.sort)).hom := by
    have recovery := D.wholeComparisonEquiv_recovers F ρ h a α ha q ranks G pin.vertex r
    exact (congrArg (fun e => (e.onSort pin.sort).hom) recovery).trans
      (congrArg Iso.hom (((G.val pin.vertex).val r).evaluate_onSort pin.sort))
  exact pin_iff_matrix R _ _ pin.source pin.target
    ((F.evaluate.val.model (ρ.obj pin.vertex)).carrierRank ((a pin.vertex).onSort pin.sort)).1.quasiCoherent f _ readout

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
