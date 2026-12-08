import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientPoints
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateBaseChange

/-! # Evaluation in both supported coefficient/context orders

The actual coefficient/context comparison has identity prescribed-rank
readouts. Accordingly the two actual external identifications induce equal
forward and inverse state functions in those charts, and every retained
polynomial in their matrix probes gives the same value.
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
variable (A : IndexedContextInput P Q same T U)
  {D E : IndexedSemanticDiagram P (R := R)} (φ : D.1 ⟶ E.1) (v : Q.Vertex)
  (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
  (base : α.hom.base = (T.theory.toTheoryIndex.theory v).map φ)

variable {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

variable (K : Type u) [CommRing K] [Algebra S K]

local notation "LeftAlpha" => externalEndpointCoefficientThenContext
  P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b
local notation "RightAlpha" => externalEndpointContextThenCoefficient
  P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b
local notation "LeftReadout" => externalEndpointPointEquiv Cctx Q same
  (D := ctx (object P b D)) (E := ctx (object P b E)) v LeftAlpha K
local notation "RightReadout" => externalEndpointPointEquiv Cctx Q same
  (D := object Cctx b (ctx D)) (E := object Cctx b (ctx E)) v RightAlpha K

/-- The two actual transported whole identifications give the same full
point equivalence in the prescribed-rank charts compared by κ. -/
theorem indexedContextExternalEndpointCoefficient_pointEquiv :
    LeftReadout = RightReadout := by
  apply Equiv.ext
  intro p
  simp only [externalEndpointPointEquiv_apply]
  exact congrFun (indexedContextExternalEndpointCoefficient_chart P Q same T U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b K) p

/-- Retained forward and inverse entries, evaluated with the same
coefficient specialization, give the same polynomial value in both
orders of the actual transport. -/
theorem indexedContextExternalEndpointCoefficient_evaluation
    {σ : Type u₁} {τ : Type u₂}
    (forward : σ → (Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) ×
      ((Σ s, Fin (rankAtShape (Cctx E.1) Q (same E.1) v s) → K) → K))
    (reverse : τ → (Σ s, Fin (rankAtShape (Cctx E.1) Q (same E.1) v s) → K) ×
      ((Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) → K))
    (coeff : BaseRing (R := S) (Cctx D.1) →ₐ[S] K)
    (p : MvPolynomial (σ ⊕ τ) (BaseRing (R := S) (Cctx D.1))) :
    MvPolynomial.eval₂ coeff.toRingHom (endpointProbeValues LeftReadout forward reverse) p =
      MvPolynomial.eval₂ coeff.toRingHom (endpointProbeValues RightReadout forward reverse) p := by
  rw [indexedContextExternalEndpointCoefficient_pointEquiv P Q same T U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b K]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
