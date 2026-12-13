import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedEndpointObject
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSelectedEndpointTriangle

/-! # The endpoint equation after declaration restriction

## Implementation notes

Apply the supported triangle at the chosen vertex to the actual
comparison of admitted records. The marks on the identifications
supply representatives, not an additional equality of index arrows.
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


variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "K" => indexedContextOriginalDiagramIndex P S same J U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A

open RealizationFamilies PolynomialCandidateNativePins

variable (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    {l : I} (Z : IndependentLawfulObjects (P := P) T l) (v : S.Vertex)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid K T
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "res" => restrictedLocus U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl
local notation "F" => originalEndpointAt J decl v
local notation "F₁" => originalEndpointAt K smallDecl v
local notation "a" => vertexRealization (same := same) Z v
local notation "marked" => SupportedVertexEndpoint J decl Z v
local notation "cut" => retainedEndpointObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl Z v
variable (support : IndexedEndpointQuotientSupport P S same J U A l v)

include support in
/-- Every original comparison in Construction 8.8 satisfies
the restricted equation with the same chosen representatives. -/
theorem retainedEndpoint_triangle {x y : marked} (m : x ⟶ y) :
    letI := G
    letI := H
    (F₁).map ((res).map m.hom.fst) ≫ (cut y).iso.hom = (cut x).iso.hom := by
  letI := G
  letI := H
  have h := endpointFiber_hom_condition F a m.hom
  have eq := congrArg (fun t : (F).obj x.1.fst ⟶ a => t.iso.hom) h
  apply Core.hom_ext
  exact selectedEndpoint_triangle U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport J A x.1.fst.obj.2 y.1.fst.obj.2 Z x.2.val y.2.val v support
    m.hom.fst.hom.val x.1.iso.hom.iso y.1.iso.hom.iso x.2.property y.2.property eq

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
