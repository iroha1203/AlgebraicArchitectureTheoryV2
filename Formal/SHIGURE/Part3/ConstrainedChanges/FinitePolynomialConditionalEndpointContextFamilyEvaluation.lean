import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextCoefficientOrders
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointProbeEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientEvaluation

/-! # Evaluation of the actual coefficient/context transport orders

The same original marked record in both orders specializes the retained
coefficients at the same whole-diagram point. The original comparison
also identifies the two full prescribed-rank point equivalences.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients PolynomialTotalTerminals PolynomialSupportedTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

variable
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

variable (A : IndexedContextInput P Q same T U) (E : IndexedSemanticDiagram P (R := R))
  {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

local notation "vertex" => selectedVertex Q edge side
local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "newEndpoint" => FinitePolynomialConditional.endpoint (R := S) Cctx Q same TCctx edge side
local notation "Ecoeff" => object P b E
local notation "oldAlpha" => fixedEndpointAlphaAtShape P Q same T edge side E

variable (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
  (show Q.Vertex from selectedVertex Q edge side))

local notation "leftOrder" => endpointCoefficientThenContextFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "rightOrder" => endpointContextThenCoefficientFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "Eleft" => ctx Ecoeff
local notation "Eright" => object Cctx b (ctx E)

variable {K : Type u} [CommRing K] [Algebra S K] {q : ℕ}

/-- Both concrete endpoint functors evaluate the same retained polynomial
data on the same marked record. The original κ identifies the rank probes,
and the owning whole-diagram equality identifies their coefficient points. -/
theorem endpointCoefficientContextFamily_probeValue
    (data : IndexedEndpointPolynomialProbes (S := S)
      (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport) Q same (selectedVertex Q edge side) (Sigma.fst E) q)
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    fixedEndpointProbeValue TCctx edge side Eleft (K := K) data ((leftOrder).obj x) =
      fixedEndpointProbeValue TCctx edge side Eright (K := K) data ((rightOrder).obj x) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  have left := endpointCoefficientThenContextFunctor_alpha P Q same T edge side U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support x
  have right := endpointContextThenCoefficientFunctor_alpha P Q same T edge side U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support x
  have hDiagram := indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport b x.1.fst
  have hProbe := indexedContextExternalEndpointCoefficient_pointEquiv
    P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    A (D := x.1.fst) (E := E) x.2.val vertex (oldAlpha x.1) x.2.property b K
  simp only [fixedEndpointProbeValue_formula, left, right]
  exact congrArg₂ (data.value (K := K) (i := x.1.fst.1)) hDiagram hProbe

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
