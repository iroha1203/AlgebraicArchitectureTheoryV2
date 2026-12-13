import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFamilyPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFamilyNaturality

/-!
# The owning mixed-order comparison on the conditional and strict endpoints

## Implementation notes

Rebase at the actual fixed comparison, then lift the same diagram comparison through the
evaluated pullback and its strict presentation. The evaluation map carries the original subset
value on its second projection. Reconstructing the witness from a newly evaluated object would
require an extra identification with the original subset point.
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
  (rightInvariant : fixedEndpointProbesInvariant
    (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    Q same (indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A) edge side
    (object (indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport) b (indexedContextObject P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport E)) (K := K) retained)

local notation "sourceEvaluation" =>
  markedEndpointCoefficientProbeEvaluation P Q same T edge side E b (K := K) original sourceInvariant
local notation "rightEvaluation" =>
  fixedEndpointProbeEvaluation TCctx edge side Eright (K := K) retained rightInvariant

local notation "κ" => indexedSemanticContextCoefficientIso P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b
local notation "wholeEquality" => indexedContextCoefficient_object P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport b
local notation "fixedComparison" => Functor.mapIso newEndpoint (eqToIso (wholeEquality E))
local notation "rebasedOrder" => Functor.comp leftOrder (endpointFiberRebase newEndpoint fixedComparison)
local notation "comparison" => endpointCoefficientContextFamily_comparison P Q same T edge side
  U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "rightValue" => endpointContextThenCoefficient_probeValue P Q same T edge side
  U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
  (K := K) original retained sourceInvariant rightInvariant

/-- With supported endpoint probes and comparison invariance, use the mixed comparison to preserve
the selected value of (8.1) after rebasing. -/
private theorem rebasedProbeValue
    (probeSupport : IndexedEndpointPolynomialProbeSupport P Q same edge side U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport Ecoeff original retained)
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    ((rightEvaluation).obj ((rebasedOrder).obj x)).as = ((sourceEvaluation).obj x).as := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  exact (Discrete.eq_of_hom ((rightEvaluation).map ((comparison).hom.app x))).trans (rightValue probeSupport x)

local notation "rebasedValue" => rebasedProbeValue P Q same T edge side U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport A E b support (K := K) original retained
  sourceInvariant rightInvariant slots

/-- Compare the two actual evaluated routes over the same fixed endpoint.
Rebasing uses the owner’s comparison at the fixed diagram, and each resulting
component keeps the original permitted value. -/
def endpointCoefficientContextEvaluatedComparison (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  evaluatedPullbackTransportComparison sourceEvaluation rightEvaluation V rebasedOrder rightOrder
    comparison rebasedValue (rightValue slots)

local notation "evaluatedComparison" => endpointCoefficientContextEvaluatedComparison P Q same T
  edge side U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b
  support (K := K) original retained slots sourceInvariant rightInvariant

/-- The first and second projections read the actual whole diagram comparison
and the identity on the same chosen evaluated witness. -/
theorem endpointCoefficientContextEvaluatedComparison_hom (V : Set (Fin q → K))
    (x : EvaluatedFiber sourceEvaluation V) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    (((evaluatedComparison V).hom.app x).fst).fst = (κ).hom.app x.fst.1.fst ∧
      ((evaluatedComparison V).hom.app x).snd = 𝟙 x.snd := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  refine ⟨?_, rfl⟩
  change eqToHom (wholeEquality x.fst.1.fst) = (κ).hom.app x.fst.1.fst
  exact (indexedSemanticContextCoefficientIso_hom_app P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A b x.fst.1.fst).symm

/-- The strict displays carry the same conditional comparison into the
chosen fixed-endpoint presentation. -/
def endpointCoefficientContextStrictComparison (V : Set (Fin q → K)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  Functor.isoWhiskerRight (evaluatedComparison V) (evaluatedPresentation
    (strictEndpointPresentation targetEdge side ((newEndpoint).obj Eright)) rightEvaluation V).inverse

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
