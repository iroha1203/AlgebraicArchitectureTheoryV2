import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedEndpointTriangle

/-! # Supported restriction on the entire fixed fiber

## Implementation notes

Use the prescribed restriction on the original admitted records.
The endpoint triangle supplies the comparison equation for
the external identification without forgetting its two directions.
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
local notation "cut" => retainedEndpointObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl Z v
variable (support : IndexedEndpointQuotientSupport P S same J U A l v)

/-- Corollary 8.9. A supported restriction takes every original
comparison to the corresponding restricted fixed comparison. -/
def retainedEndpointFunctor :
    letI := H
    marked ⥤ EndpointFiber F₁ b := by
  letI := G
  letI := H
  exact {
    obj := cut
    map := fun {x y} m => endpointFiberHom F₁ b (x := cut x) (y := cut y) ((res).map m.hom.fst)
      (retainedEndpoint_triangle U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport J A decl Z v support m)
    map_id := fun x => CategoryTheory.Limits.CategoricalPullback.hom_ext
      ((res).map_id x.1.fst) (Subsingleton.elim _ _)
    map_comp := fun f g => CategoryTheory.Limits.CategoricalPullback.hom_ext
      ((res).map_comp f.hom.fst g.hom.fst) (Subsingleton.elim _ _) }

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
