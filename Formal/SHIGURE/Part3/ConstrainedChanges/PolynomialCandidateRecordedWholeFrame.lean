import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedFrameAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedWholeComparison

/-! # Component action of a recorded comparison

## Implementation notes

The pulled execution acts on a source frame by the matrix originally
supplied on the common chart. The target frame includes the prescribed
rank transport, even if two sorts have the same rank.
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

open PolynomialCandidateNativePins

/-- The entire comparison of Theorem 8.6, restricted to the common
chart, acts on the actual source basis by the recorded matrix. -/
theorem wholeComparison_frameAction (G : D.DiagramMatrices F ρ a α ha q ranks)
    (z : P.shape.Vertex) (r : (R).I₀) (s : (P.signature z).SortType) :
    map (Marked.freeModuleSheaf ((R).X r) (P.rank z s))
      ((nativePolynomialPullback ((R).f r)).map
        ((D.wholeComparisonEquiv F ρ h a α ha q ranks G).val.hom.app
          ((Quotient.functor P.shape.NamedRelation).obj z))) ⟨s, (src z r s).hom⟩ =
      frameAction ⟨(a z).onSort s, (dst z r s).hom⟩ (((G.val z).val r).matrices s) := by
  let W := D.wholeComparisonEquiv F ρ h a α ha q ranks G
  let c := readIndependentEndpoint D.evaluate.val F.evaluate.val D.evaluate.property ρ h a α ha W z
  have localEq := D.wholeComparisonEquiv_recovers F ρ h a α ha q ranks G z r
  have acts := boundedFrameAction (D.evaluate.val.model z) (F.evaluate.val.model (ρ.obj z))
    (a z) (α z) (ha z) c ((R).f r) s (src z r s) (dst z r s)
    (((G.val z).val r).matrices s) (congrArg (fun e => e.onSort s) localEq)
  have native := readIndependentEndpoint_spec D.evaluate.val F.evaluate.val D.evaluate.property
    ρ h a α ha W z
  have forwards := (congrArg (fun w => w.toHom) native).trans
    (totalEndpointIso_ofIso_toHom (sheafPolynomialDiagramSemantics T.left)
      (W.val.app ((Quotient.functor P.shape.NamedRelation).obj z)))
  rw [forwards] at acts
  exact acts

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
