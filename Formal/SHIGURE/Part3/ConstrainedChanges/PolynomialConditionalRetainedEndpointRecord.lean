import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedEndpointFunctor

/-! # The underlying diagram of a supported restriction

## Implementation notes

The actual restriction of the admitted diagram is recovered
on the nose by forgetting the two external identifications.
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
local notation "res" => restrictedLocus U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl
local notation "F" => originalEndpointAt J decl v
local notation "a" => vertexRealization (same := same) Z v
local notation "marked" => SupportedVertexEndpoint J decl Z v
variable (support : IndexedEndpointQuotientSupport P S same J U A l v)

open CategoryTheory.Limits

/-- Discard just the chosen representative in Corollary 8.9.
The identification remains part of the endpoint record. -/
def supportedEndpointForget :
    letI := G
    marked ⥤ EndpointFiber F a := by
  letI := G
  exact { obj := fun x => x.1, map := fun m => m.hom }

/-- Construction 8.8. Under the two projections the supported
external restriction agrees with the original diagram restriction. -/
theorem retainedEndpointFunctor_record :
    letI := G
    letI := H
    retainedEndpointFunctor U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport J A decl Z v support ⋙ CategoricalPullback.π₁ _ _ =
      supportedEndpointForget J decl Z v ⋙ CategoricalPullback.π₁ _ _ ⋙ res := by
  letI := G
  letI := H
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
