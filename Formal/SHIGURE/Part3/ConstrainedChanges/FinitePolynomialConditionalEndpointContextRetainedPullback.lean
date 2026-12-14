import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedPullbackTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextRetainedProbeEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # The indexed retained evaluation on the actual conditional pullback

Its source evaluation is the stated original finite polynomial evaluation,
read on the original marked endpoints. The actual supported context
functor preserves the value by the relative coefficient and slot proof.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients PolynomialTotalTerminals PolynomialSupportedTerminals
  FinitePolynomialCandidateBaseChange

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

/-- Construction 8.8 requires comparison invariance on the complete
fixed-endpoint groupoid. Apply the same condition before and after
restriction, including comparisons outside the image of the marked fiber. -/
abbrev fixedEndpointProbesInvariant {K : Type u} [CommRing K] [Algebra R K] {q : ℕ}
    (fixed : IndexedSemanticDiagram P (R := R))
    (data : IndexedEndpointPolynomialProbes (S := R) P Q same
      (selectedVertex Q edge side) fixed.1 q) : Prop :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  let endpoint := FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
  ∀ {x y : EndpointFiber endpoint (endpoint.obj fixed)}, (x ⟶ y) →
    fixedEndpointProbeValue T edge side fixed (K := K) data x =
      fixedEndpointProbeValue T edge side fixed (K := K) data y

local notation "endpoint" => FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
local notation "vertex" => selectedVertex Q edge side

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

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "ctxEndpoint" => FinitePolynomialConditional.endpoint (R := R) Cctx Q same TCctx edge side
local notation "ctxFunctor" => indexedSemanticContextFunctor (R := R) P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
variable (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
  (show Q.Vertex from selectedVertex Q edge side))
  {K : Type u} [CommRing K] [Algebra R K] {q : ℕ}
  (original : IndexedEndpointPolynomialProbes (S := R) P Q same
    (selectedVertex Q edge side) (Sigma.fst E) q)
  (retained : IndexedEndpointPolynomialProbes (S := R)
    (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport) Q same (selectedVertex Q edge side) (Sigma.fst E) q)

local notation "oldFiber" => EndpointFiber endpoint (Functor.obj endpoint E)
local notation "selected" => supportedEndpointContextFunctor P Q same T edge side U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E support

/-- Forget the chosen supported representative while retaining the
original complete endpoint record and arrow. -/
def forgetEndpointRepresentative :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    MarkedIndexedEndpoint P Q same T edge side E ⥤ oldFiber := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact {
    obj := fun x => x.1
    map := fun f => f.hom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

variable (originalInvariant : fixedEndpointProbesInvariant P Q same T edge side E (K := K) original)
  (retainedInvariant : fixedEndpointProbesInvariant
    (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    Q same (indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A) edge side
    (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport E) (K := K) retained)

local notation "oldEvaluation" => fixedEndpointProbeEvaluation T edge side E (K := K) original originalInvariant
local notation "newEvaluation" =>
  fixedEndpointProbeEvaluation TCctx edge side (ctx E) (K := K) retained retainedInvariant
local notation "markedEvaluation" => Functor.comp
  (forgetEndpointRepresentative P Q same T edge side E) oldEvaluation
local notation "targetEdge" => FinitePolynomialConditional.edgeReadout (R := R) Cctx Q same TCctx edge

/-- The supported relative coordinate proof gives the evaluation comparison
on the genuine conditional pullback with the same subset witness.

The marked source supplies a representative index arrow for the original external identification. The supported restriction uses this arrow to transport the original endpoint comparison. -/
def supportedEndpointContextRetainedConditionalMap
    (slots : IndexedEndpointPolynomialProbeSupport P Q same edge side U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E original retained)
    (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  evaluatedPullbackTransport markedEvaluation newEvaluation V selected (fun x =>
    supportedEndpointContext_probeValue P Q same T edge side U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A E (K := K) original retained slots x)

/-- Apply the same retained evaluation on the strict displayed target,
using the existing equivalence to present the retained restriction of the
whole record with its retained fixed identification. The input record has
a supported quotient representative, and both evaluation invariance proofs
are required on their respective full fixed-endpoint comparison groupoids. -/
def supportedEndpointContextRetainedStrictMap
    (slots : IndexedEndpointPolynomialProbeSupport P Q same edge side U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E original retained)
    (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  supportedEndpointContextRetainedConditionalMap P Q same T edge side U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A E support (K := K) original retained
      originalInvariant retainedInvariant slots V ⋙
    (evaluatedPresentation
      (strictEndpointPresentation targetEdge side ((ctxEndpoint).obj (ctx E))) newEvaluation V).inverse

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
