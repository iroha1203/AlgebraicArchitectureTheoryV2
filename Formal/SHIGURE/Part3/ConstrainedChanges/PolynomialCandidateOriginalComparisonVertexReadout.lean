import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapEndpoints

/-! # Original comparison matrices in the actual chart vertex frames -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal
open PolynomialCandidatePairwiseFrames

/-- Use the canonical map to the spectrum to undo the change of coefficients on GL entries in
Theorem 8.6. -/
private theorem gammaBasisIdentity {X : Scheme.{u}} {sig : Signature.{u}}
    (m : sig.SortType → ℕ) (G : PolynomialBasisFamily Γ(X, ⊤) m) :
    PolynomialBasisFamily.mapRing X.toSpecΓ.appTop.hom
      (PolynomialBasisFamily.mapRing
        (Scheme.ΓSpecIso (.of Γ(X, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G) = G := by
  funext s
  apply Units.ext
  funext j k
  change X.toSpecΓ.appTop.hom
    ((Scheme.ΓSpecIso (.of Γ(X, ⊤))).commRingCatIsoToRingEquiv.symm (G s j k)) = G s j k
  rw [Scheme.toSpecΓ_appTop]
  exact (Scheme.ΓSpecIso (.of Γ(X, ⊤))).commRingCatIsoToRingEquiv.apply_symm_apply _

/-- The same spectrum full GL pulls back to the corresponding actual free-frame map. -/
theorem specFramedGL_pullGamma {X : Scheme.{u}} {sig : Signature.{u}}
    (m : sig.SortType → ℕ) (A B : sig.SortType → (Spec (.of Γ(X, ⊤))).Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of Γ(X, ⊤))) (m s) ≅ A s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of Γ(X, ⊤))) (m s) ≅ B s)
    (G : PolynomialBasisFamily Γ(X, ⊤) m) (s : sig.SortType) :
    (Scheme.Modules.pullback X.toSpecΓ).map
        (((specFreeChartCarrierIsoBasisEquiv m A B a b).symm G s).hom) =
      (canonicalPulledFrame m A a X.toSpecΓ s).inv ≫
        (polynomialBasisSheafAutomorphismMulEquiv X m G s).hom ≫
        (canonicalPulledFrame m B b X.toSpecΓ s).hom := by
  let G₀ := PolynomialBasisFamily.mapRing
    (Scheme.ΓSpecIso (.of Γ(X, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G
  have read := framedGL_pullback m A B a b X.toSpecΓ G₀ s
  have ring : PolynomialBasisFamily.mapRing X.toSpecΓ.appTop.hom G₀ = G := gammaBasisIdentity m G
  rw [ring] at read
  exact read.symm

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (r : cover.I₀) (z : P.shape.Vertex) (w : Q.shape.Vertex)
    (a : Interpretation (P.theory z) (Q.theory w))
    (ranks : ∀ s, Q.rank w (a.onSort s) = P.rank z s)
    (G : ChartVertexGL D E r z w a ranks)

local notation "srcModel" => Realization.model (D.chartNativeData r) z
local notation "dstModel" => Realization.model (E.chartNativeData r) w
local notation "srcFrame" => Realization.frame (D.chartNativeData r) z
local notation "dstFrame" => Realization.frame (E.chartNativeData r) w

/-- The target frame on the actual cover member carries the original
translation and its specified rank equality. -/
def chartVertexTargetFrame (s : (P.signature z).SortType) :
    RealizationFamilies.Marked.freeModuleSheaf (cover.X r) (P.rank z s) ≅
      (E.model r w).str.carrier (a.onSort s) :=
  canonicalPulledFrame (P.rank z) (fun t => (dstModel).str.carrier (a.onSort t))
    (PolynomialCandidateChartEndpoints.targetFrame
      (e := Q.degree w) (B := dstModel) (target := dstFrame) (a := a) (ranks := ranks))
    (cover.X r).toSpecΓ s

/-- In the two actual chart frames the constructed vertex comparison
has exactly the supplied full GL; the Γ–Spec scalar change cancels. -/
theorem chartVertexEndpoint_onSort_gl (s : (P.signature z).SortType) :
    ((D.chartVertexEndpoint E r z w a ranks G).onSort s).hom =
      (D.frame r z s).inv ≫ (polynomialBasisSheafAutomorphismMulEquiv (cover.X r) (P.rank z) G.matrices s).hom ≫
        (E.chartVertexTargetFrame (P := P) r z w a ranks s).hom := by
  let b := PolynomialCandidateChartEndpoints.targetFrame
    (e := Q.degree w) (B := dstModel) (target := dstFrame) (a := a) (ranks := ranks)
  let E₀ := specFreeChartCarrierIsoBasisEquiv (P.rank z) (srcModel).str.carrier
    (fun t => (dstModel).str.carrier (a.onSort t)) srcFrame b
  have read : ((D.affineChartVertexEndpoint E r z w a ranks G).onSort s).hom =
      (E₀.symm G.matrices s).hom :=
    congrArg Iso.hom (D.affineChartVertexEndpoint_onSort_basis E r z w a ranks G s)
  have actual := congrArg Iso.hom (D.chartVertexEndpoint_onSort E r z w a ranks G s)
  have pulled := congrArg (fun h => (Scheme.Modules.pullback (cover.X r).toSpecΓ).map h) read
  exact actual.trans (pulled.trans (specFramedGL_pullGamma (P.rank z)
    (srcModel).str.carrier (fun t => (dstModel).str.carrier (a.onSort t)) srcFrame b G.matrices s))

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
