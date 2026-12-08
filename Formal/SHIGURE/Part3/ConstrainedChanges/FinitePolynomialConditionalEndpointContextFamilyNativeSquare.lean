import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextCoefficientOrders
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficient

/-! # The mixed-order identification square at the native selected vertex -/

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
local notation "κVertex" => externalEndpointContextCoefficientVertexIso P Q same U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b
local notation "Eleft" => ctx Ecoeff
local notation "Eright" => object Cctx b (ctx E)
local notation "targetAlpha" => fixedEndpointAlphaAtShape Cctx Q same TCctx edge side

local notation "vertexLeft" => fun D : IndexedSemanticDiagram P (R := R) =>
  totalAtShape (Cctx (Sigma.fst D)) Q (same (Sigma.fst D))
    (Sigma.snd (ctx (object P b D))) vertex
local notation "vertexRight" => fun D : IndexedSemanticDiagram P (R := R) =>
  totalAtShape (Cctx (Sigma.fst D)) Q (same (Sigma.fst D))
    (Sigma.snd (object Cctx b (ctx D))) vertex

/-- Reuse the normalized square at the two original native comparisons.
The only retyping at this stage is the readout of the actual object alpha. -/
theorem endpointCoefficientContextFamily_nativeSquare (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
    let D : IndexedSemanticDiagram P (R := R) := x.1.fst
    let left : (vertexLeft) D ≅ (vertexLeft) E := targetAlpha Eleft ((leftOrder).obj x)
    let right : (vertexRight) D ≅ (vertexRight) E := targetAlpha Eright ((rightOrder).obj x)
    left ≪≫ κVertex E vertex = κVertex D vertex ≪≫ right := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  let D : IndexedSemanticDiagram P (R := R) := x.1.fst
  let left : (vertexLeft) D ≅ (vertexLeft) E := targetAlpha Eleft ((leftOrder).obj x)
  let right : (vertexRight) D ≅ (vertexRight) E := targetAlpha Eright ((rightOrder).obj x)
  let α := oldAlpha x.1
  let αleft := externalEndpointCoefficientThenContext P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A (D := D) (E := E) x.2.val vertex
    α x.2.property b
  let αright := externalEndpointContextThenCoefficient P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A (D := D) (E := E) x.2.val vertex
    α x.2.property b
  have readLeft : left = αleft := endpointCoefficientThenContextFunctor_alpha P Q same T edge side
    U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support x
  have readRight : right = αright := endpointContextThenCoefficientFunctor_alpha P Q same T edge side
    U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support x
  have checked := indexedContextExternalEndpointCoefficient P Q same T U trees
    closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A (D := D) (E := E)
    x.2.val vertex α x.2.property b
  calc
    left ≪≫ κVertex E vertex = αleft ≪≫ κVertex E vertex :=
      congrArg (fun iso : (vertexLeft) D ≅ (vertexLeft) E => iso ≪≫ κVertex E vertex) readLeft
    _ = κVertex D vertex ≪≫ αright := checked
    _ = κVertex D vertex ≪≫ right :=
      congrArg (fun iso : (vertexRight) D ≅ (vertexRight) E => κVertex D vertex ≪≫ iso) readRight.symm

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
