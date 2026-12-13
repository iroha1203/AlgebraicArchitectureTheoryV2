import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointSupportedComparisons

/-! # Supported equality on the original endpoint indices

## Implementation notes

Use the same supported quotient comparisons as for finite free
diagrams. Only the original derivations enter, independently
of the sheaf or affine realization at the endpoint.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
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

/-- The equal quotient labels in the original endpoint triangle
remain equal in the context of Corollary 8.9. -/
theorem retainedEndpointTheory {i j l : I} (φ : i ⟶ j) (ψ : j ⟶ l) (χ : i ⟶ l)
    (v : S.Vertex) (support : IndexedEndpointQuotientSupport P S same J U A l v)
    (h : J.theory.map φ v ≫ J.theory.map ψ v = J.theory.map χ v) :
    (K).theory.map φ v ≫ (K).theory.map ψ v = (K).theory.map χ v := by
  rw [← J.theory.map_comp] at h
  rw [← (K).theory.map_comp]
  obtain ⟨⟨w, hw⟩⟩ := support i (φ ≫ ψ) χ h
  exact indexedContextTheoryMap_eq_of_supportedComparison P S same J U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A v w hw

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
