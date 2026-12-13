import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSupportedVertexEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSelectedEndpointIso
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedLocus

/-! # The supported endpoint of the restricted independent record

## Implementation notes

Apply the restriction of the original independent locus.
Only the identification at the chosen end is external. The
diagram, its admission and its marks use Theorem 8.6.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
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

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "K" => indexedContextOriginalDiagramIndex P S same J U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

open RealizationFamilies PolynomialCandidateNativePins

variable (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    {l : I} (Z : IndependentLawfulObjects (P := P) T l) (v : S.Vertex)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid K T
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "res" => restrictedLocus U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl
local notation "F₁" => originalEndpointAt K smallDecl v
local notation "b" => vertexRealization (P := Qctx) (same := same) (smLaw l Z) v
local notation "marked" => SupportedVertexEndpoint J decl Z v

/-- Corollary 8.9. The restricted record has the identification
induced by the supported external translation, in both directions. -/
def retainedEndpointObject (x : marked) :
    letI := H
    EndpointFiber F₁ b := by
  letI := G
  letI := H
  let α := selectedEndpointIso U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A x.1.fst.obj.2 Z x.2.val v x.1.iso.hom.iso x.2.property
  exact endpointFiberObj F₁ b ((res).obj x.1.fst) (Core.isoMk α)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
