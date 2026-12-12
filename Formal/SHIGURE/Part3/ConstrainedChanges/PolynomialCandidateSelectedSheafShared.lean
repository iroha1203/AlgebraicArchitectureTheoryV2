import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedDiagram

/-! # Shared positions of supported sheaf diagrams

## Implementation notes

Read both occurrences of a shared sort at the original edge, using
the sort component of the selected generator for the target.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (es : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (us : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us

/-- Theorem 8.6, step 5. Any occurrence shared in the selected
diagram already has an original shared frame by Definition 8.5. -/
theorem selectedSheafShared (v : P.shape.Vertex) (s : Selected.SortName (U v))
    (h : IsOriginalSharedSort Qctx v s) : IsOriginalSharedSort P v s.val := by
  rcases h with ⟨⟨⟨e, rfl⟩, ⟨a, ha⟩⟩, rfl⟩ | ⟨⟨⟨e, rfl⟩, ⟨a, ha⟩⟩, rfl⟩
  · exact isOriginalSharedSource P e a.val ha
  · exact isOriginalSharedTarget P e a.val ha

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
