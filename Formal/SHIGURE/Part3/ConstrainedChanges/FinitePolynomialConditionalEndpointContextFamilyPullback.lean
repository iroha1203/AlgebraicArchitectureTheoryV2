import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFamilyEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextRetainedPullback

/-! # Both coefficient/context orders on polynomial conditional records -/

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

/-- The complete fixed-endpoint groupoid preserves the given probe value. -/
abbrev fixedEndpointProbesInvariant {K : Type u} [CommRing K] [Algebra R K] {q : ℕ}
    (fixed : IndexedSemanticDiagram P (R := R))
    (data : IndexedEndpointPolynomialProbes (S := R) P Q same
      (selectedVertex Q edge side) fixed.1 q) : Prop :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  let endpoint := FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
  ∀ {x y : EndpointFiber endpoint (endpoint.obj fixed)}, (x ⟶ y) →
    fixedEndpointProbeValue T edge side fixed (K := K) data x =
      fixedEndpointProbeValue T edge side fixed (K := K) data y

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

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "newEndpoint" => FinitePolynomialConditional.endpoint (R := S) Cctx Q same TCctx edge side
local notation "Ecoeff" => object P b E

variable (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
  (show Q.Vertex from selectedVertex Q edge side))

local notation "leftOrder" => endpointCoefficientThenContextFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "rightOrder" => endpointContextThenCoefficientFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "Eleft" => ctx Ecoeff
local notation "Eright" => object Cctx b (ctx E)

variable {K : Type u} [CommRing K] [Algebra S K] {q : ℕ}

local notation "markCoeff" => markedEndpointCoefficient P Q same T edge side b E
local notation "targetEdge" => FinitePolynomialConditional.edgeReadout (R := S) Cctx Q same TCctx edge

variable
  (original : IndexedEndpointPolynomialProbes (S := S) P Q same (selectedVertex Q edge side) (Sigma.fst E) q)
  (retained : IndexedEndpointPolynomialProbes (S := S)
    (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport) Q same (selectedVertex Q edge side) (Sigma.fst E) q)
  (slots : IndexedEndpointPolynomialProbeSupport P Q same edge side U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport (object P b E) original retained)
  (sourceInvariant : fixedEndpointProbesInvariant P Q same T edge side (object P b E) (K := K) original)
  (leftInvariant : fixedEndpointProbesInvariant
    (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    Q same (indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A) edge side
    (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport (object P b E)) (K := K) retained)
  (rightInvariant : fixedEndpointProbesInvariant
    (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    Q same (indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A) edge side
    (object (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport) b (indexedContextObject P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport E)) (K := K) retained)

/-- Evaluate the original marked record at the chosen coefficient test algebra
using its native coefficient transport and original polynomial presentation. -/
abbrev markedEndpointCoefficientProbeEvaluation :=
  Functor.comp markCoeff (Functor.comp (forgetEndpointRepresentative P Q same T edge side Ecoeff)
    (fixedEndpointProbeEvaluation T edge side Ecoeff (K := K) original sourceInvariant))

local notation "sourceEvaluation" =>
  markedEndpointCoefficientProbeEvaluation P Q same T edge side E b (K := K) original sourceInvariant
local notation "leftEvaluation" =>
  fixedEndpointProbeEvaluation TCctx edge side Eleft (K := K) retained leftInvariant
local notation "rightEvaluation" =>
  fixedEndpointProbeEvaluation TCctx edge side Eright (K := K) retained rightInvariant

/-- Coefficient transport followed by context restriction carries the chosen
subset object and gluing for the original two-fiber product. -/
def endpointCoefficientThenContextConditionalMap (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  evaluatedPullbackTransport sourceEvaluation leftEvaluation V leftOrder (fun x =>
    supportedEndpointContext_probeValue P Q same T edge side U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A Ecoeff (K := K) original retained slots
      ((markCoeff).obj x))

/-- The context-first record has the original authored value in the chosen
coefficient test algebra. -/
theorem endpointContextThenCoefficient_probeValue
    (probeSupport : IndexedEndpointPolynomialProbeSupport P Q same edge side U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport Ecoeff original retained)
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    ((rightEvaluation).obj ((rightOrder).obj x)).as = ((sourceEvaluation).obj x).as := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  exact (endpointCoefficientContextFamily_probeValue P Q same T edge side U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A E b support (K := K) retained x).symm.trans
    (supportedEndpointContext_probeValue P Q same T edge side U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A Ecoeff (K := K) original retained probeSupport
      ((markCoeff).obj x))

/-- Context restriction followed by coefficient transport carries that same
subset object, since the two actual fixed-endpoint orders have equal probe
values on the same original marked record. -/
def endpointContextThenCoefficientConditionalMap (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  evaluatedPullbackTransport sourceEvaluation rightEvaluation V rightOrder
    (endpointContextThenCoefficient_probeValue P Q same T edge side U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A E b support (K := K) original retained
      sourceInvariant rightInvariant slots)

local notation "leftConditional" => endpointCoefficientThenContextConditionalMap P Q same T edge
  side U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
  (K := K) original retained slots sourceInvariant leftInvariant
local notation "rightConditional" => endpointContextThenCoefficientConditionalMap P Q same T edge
  side U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
  (K := K) original retained slots sourceInvariant rightInvariant

/-- Display the selected endpoint literally after the coefficient-first route. -/
def endpointCoefficientThenContextStrictMap (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  leftConditional V ⋙ (evaluatedPresentation
    (strictEndpointPresentation targetEdge side ((newEndpoint).obj Eleft)) leftEvaluation V).inverse

/-- Display the selected endpoint literally after the context-first route. -/
def endpointContextThenCoefficientStrictMap (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  rightConditional V ⋙ (evaluatedPresentation
    (strictEndpointPresentation targetEdge side ((newEndpoint).obj Eright)) rightEvaluation V).inverse

/-- Both routes carry the same subset witness of the original marked record
through the conditional and strict pullbacks. -/
theorem endpointCoefficientContextFamily_witness (V : Set (Fin q → K))
    (x : EvaluatedFiber sourceEvaluation V) :
    ((leftConditional V).obj x).snd = x.snd ∧
      ((rightConditional V).obj x).snd = x.snd ∧
      ((endpointCoefficientThenContextStrictMap P Q same T edge side U trees closed fixedSorts
        fixedTotals fixedQuantities extraSupport unitSupport A E b support (K := K) original retained
        slots sourceInvariant leftInvariant V).obj x).snd = x.snd ∧
      ((endpointContextThenCoefficientStrictMap P Q same T edge side U trees closed fixedSorts
        fixedTotals fixedQuantities extraSupport unitSupport A E b support (K := K) original retained
        slots sourceInvariant rightInvariant V).obj x).snd = x.snd :=
  ⟨rfl, rfl, rfl, rfl⟩

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
