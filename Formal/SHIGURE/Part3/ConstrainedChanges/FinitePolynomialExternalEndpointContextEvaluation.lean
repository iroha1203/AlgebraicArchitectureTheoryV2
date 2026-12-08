import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextPoints
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRetainedCoordinates
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextChartMap

/-! # Retained polynomial evaluation on the actual restricted endpoint

The coordinate functions come from the original and restricted whole state
maps, in both directions. The coefficient map comes from the actual
restriction of the universal whole diagram.
-/

universe u u₁ u₂

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients
  FinitePolynomialCandidateBaseChange

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "ctx" => indexedContextObject P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "ctxIso" => indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- The actual relative chart map of the supported context at one
original index, stated using the indexed chart rings on both sides. -/
def indexedContextRelativeChartMap (i : I) :
    BaseRing (R := R) (Cctx i) →ₐ[R] BaseRing (R := R) (P i) :=
  supportedDiagramRelativeChartMap (R := R) (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)

variable (A : IndexedContextInput P Q same T U)
  {D E : IndexedSemanticDiagram P (R := R)} (φ : D.1 ⟶ E.1) (v : Q.Vertex)
  (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
  (base : α.hom.base = (T.theory.toTheoryIndex.theory v).map φ)

variable (K : Type u) [CommRing K] [Algebra R K]

local notation "Orig" => externalEndpointPointEquiv P Q same v α K
local notation "Selected" => externalEndpointPointEquiv Cctx Q same (D := ctx D) (E := ctx E) v
  (ctxIso A φ v (Sigma.snd D) (Sigma.snd E) α base) K
local notation "keep" => fun i => contextRankPointsForget (P i) (U i) (trees i) (closed i)
  (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
  Q (same i) K v
local notation "ξ" => indexedContextRelativeChartMap (R := R) P U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport (Sigma.fst D)

/-- Evaluating a retained polynomial on the actual restricted external
identification agrees with evaluating its original lift. The two support
conditions say that the chosen basis vectors and output coordinates lie in
the retained sorts, in the respective forward and inverse directions. -/
theorem indexedContextExternalEndpoint_retained_evaluation
    {σ σ' : Type u₁} {τ τ' : Type u₂}
    (slotF : σ' → σ) (slotR : τ' → τ)
    (f : σ → (Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) ×
      ((Σ s, Fin (rankAtShape (P E.1) Q (same E.1) v s) → K) → K))
    (r : τ → (Σ s, Fin (rankAtShape (P E.1) Q (same E.1) v s) → K) ×
      ((Σ s, Fin (rankAtShape (P D.1) Q (same D.1) v s) → K) → K))
    (f' : σ' → (Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) ×
      ((Σ s, Fin (rankAtShape (Cctx E.1) Q (same E.1) v s) → K) → K))
    (r' : τ' → (Σ s, Fin (rankAtShape (Cctx E.1) Q (same E.1) v s) → K) ×
      ((Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) → K))
    (keepF : ∀ i, (f (slotF i)).1 = (keep) D.1 (f' i).1 ∧
      (f' i).2 = (f (slotF i)).2 ∘ (keep) E.1)
    (keepR : ∀ i, (r (slotR i)).1 = (keep) E.1 (r' i).1 ∧
      (r' i).2 = (r (slotR i)).2 ∘ (keep) D.1)
    (coeff : BaseRing (R := R) (P D.1) →ₐ[R] K)
    (p : MvPolynomial (σ' ⊕ τ') (BaseRing (R := R) (Cctx D.1))) :
    MvPolynomial.eval₂ (coeff.comp ξ).toRingHom (endpointProbeValues Selected f' r') p =
      MvPolynomial.eval₂ coeff.toRingHom (endpointProbeValues Orig f r)
        (MvPolynomial.rename (Sum.map slotF slotR)
          (MvPolynomial.map (R := BaseRing (R := R) (Cctx D.1))
            (S₁ := BaseRing (R := R) (P D.1)) (ξ).toRingHom p)) := by
  have square (x : Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) :
      (keep) E.1 (Selected x) = Orig ((keep) D.1 x) := by
    simp only [externalEndpointPointEquiv_apply]
    exact indexedContextExternalEndpointIso_chart P Q same T U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A φ v α base K x
  exact eval₂_retained_polynomial (A := BaseRing (R := R) (P D.1))
    (A' := BaseRing (R := R) (Cctx D.1)) (ξ).toRingHom coeff.toRingHom (Sum.map slotF slotR)
    (endpointProbeValues Orig f r) (endpointProbeValues Selected f' r')
    (endpointProbeValues_retained Orig Selected ((keep) D.1) ((keep) E.1) square
      slotF slotR f r f' r' keepF keepR) p

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
