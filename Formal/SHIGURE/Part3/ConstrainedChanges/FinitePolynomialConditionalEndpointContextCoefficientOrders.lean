import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextCoefficientMap
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientPoints

/-! # The two actual transport functors on the original marked endpoint family -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients PolynomialTotalTerminals PolynomialSupportedTerminals

/-- A retyping of the same certified input keeps its value under a
proof-dependent construction. -/
private theorem endpointCertifiedInput_congr {X Y : Type*}
    (certified : X → Prop) (value : (x : X) → certified x → Y)
    {x y : X} (same : x = y) (hx : certified x) (hy : certified y) :
    value x hx = value y hy := by
  cases same
  rfl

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
local notation "markCoeff" => markedEndpointCoefficient (R := R) (S := S) P Q same T edge side b E

variable (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
  (show Q.Vertex from selectedVertex Q edge side))

local notation "contextAtOriginal" => supportedEndpointContextFunctor (R := R) P Q same T edge side
  U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E support
local notation "contextAtCoefficient" => supportedEndpointContextFunctor (R := S) P Q same T edge side
  U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A Ecoeff support

/-- The original coefficient transport, followed by the supported context
restriction with the actual fixed coefficient-extended diagram. -/
def endpointCoefficientThenContextFunctor :
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    MarkedIndexedEndpoint P Q same T edge side E ⥤
      EndpointFiber newEndpoint ((newEndpoint).obj (ctx Ecoeff)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  exact Functor.comp markCoeff contextAtCoefficient

/-- The original context restriction, followed by the native coefficient
transport with the actual fixed restricted diagram. -/
def endpointContextThenCoefficientFunctor :
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    MarkedIndexedEndpoint P Q same T edge side E ⥤
      EndpointFiber newEndpoint ((newEndpoint).obj (object Cctx b (ctx E))) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  exact Functor.comp contextAtOriginal
    (fixedDiagramEndpointCoefficient (R := R) (S := S) Cctx Q same TCctx edge side b (ctx E))

local notation "leftOrder" => endpointCoefficientThenContextFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "rightOrder" => endpointContextThenCoefficientFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support

/-- In the first actual transport order the original whole alpha is the
coefficient-extended alpha restricted using the same original mark. -/
theorem endpointCoefficientThenContextFunctor_alpha
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    fixedEndpointAlphaAtShape Cctx Q same TCctx edge side (ctx Ecoeff) ((leftOrder).obj x) =
      externalEndpointCoefficientThenContext P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A x.2.val vertex (oldAlpha x.1) x.2.property b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  let coefficientPoint : MarkedIndexedEndpoint (R := S) P Q same T edge side Ecoeff :=
    (markCoeff).obj x
  let selectedAlpha := supportedEndpointContextAlpha P Q same T edge side U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A Ecoeff coefficientPoint
  have first := fixedEndpointAlphaAtShape_of_shape Cctx Q same TCctx edge side
    (ctx coefficientPoint.1.fst) (ctx Ecoeff) selectedAlpha
  have original := fixedDiagramEndpointCoefficient_alpha P Q same T edge side b E x.1
  have sameBase := (externalEndpointCoefficientIso_base P Q same b vertex (oldAlpha x.1)).trans x.2.property
  have second := endpointCertifiedInput_congr
    (X := totalAtShape (P coefficientPoint.1.fst.1) Q (same coefficientPoint.1.fst.1)
      coefficientPoint.1.fst.2 vertex ≅ totalAtShape (P (Ecoeff).1) Q (same (Ecoeff).1) (Ecoeff).2 vertex)
    (fun α => α.hom.base = (T.theory.toTheoryIndex.theory vertex).map x.2.val)
    (indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A x.2.val vertex coefficientPoint.1.fst.2 (Ecoeff).2)
    original coefficientPoint.2.property sameBase
  exact first.trans second

/-- In the other actual transport order the checked native coefficient
map acts on the checked restricted original alpha. -/
theorem endpointContextThenCoefficientFunctor_alpha
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    fixedEndpointAlphaAtShape Cctx Q same TCctx edge side (object Cctx b (ctx E))
        ((rightOrder).obj x) =
      externalEndpointContextThenCoefficient P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A x.2.val vertex (oldAlpha x.1) x.2.property b := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  let selectedAlpha := supportedEndpointContextAlpha P Q same T edge side U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A E x
  have first := fixedDiagramEndpointCoefficient_alpha Cctx Q same TCctx edge side b (ctx E)
    ((contextAtOriginal).obj x)
  have before := fixedEndpointAlphaAtShape_of_shape Cctx Q same TCctx edge side
    (ctx x.1.fst) (ctx E) selectedAlpha
  exact first.trans (congrArg
    (externalEndpointCoefficientIso Cctx Q same b (D := ctx x.1.fst) (E := ctx E) vertex)
    before)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
