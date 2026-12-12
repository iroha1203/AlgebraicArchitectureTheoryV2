import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOnlySorts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathNegative

/-! # Detecting a failed path after forgetting the nonlinear operations

## Implementation notes

Use the parallel integral generators of Definition 8.5. The selected
contexts retain all three sorts and omit even the observation primitive.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open ActualPathExample

/-- Theorem 8.6, step 5. Apply the independent restriction to the
integral sheaf diagram, which has no fixed blocks or extra conditions. -/
def pathSortsDiagram (A : IndependentMarkedDiagram P integral) :=
  selectedSheafDiagram P (fun v => onlySorts (diagramPresentation P v))
    (defaultDiagramPathTrees P) (onlySorts_closed P _)
    (fun f => nomatch f) (fun f => nomatch f) (fun f => nomatch f)
    (fun i => nomatch i) (fun i => nomatch i) A

/-- Construction 7.5. The selected context genuinely omits each
original total operation, including the nonlinear model's observation. -/
theorem pathSorts_omits (v : P.shape.Vertex) (f : (P.signature v).Total) :
    Declaration.total f ∉ (onlySorts (diagramPresentation P v)).declarations := by
  rintro ⟨_, h⟩
  cases h

/-- Theorem 8.6. The two actual integral collapse maps still agree
after dropping every operation and Law in the proper context. -/
theorem pathSorts_positive : (pathSortsDiagram diagram).OriginalRelations :=
  selectedSheafRelations P (fun v => onlySorts (diagramPresentation P v))
    (defaultDiagramPathTrees P) (onlySorts_closed P _)
    (fun f => nomatch f) (fun f => nomatch f) (fun f => nomatch f)
    (fun i => nomatch i) (fun i => nomatch i) diagram originalRelations

/-- Theorem 8.6. The same restriction still detects the identity
substituted for the second collapse, since the state sort remains. -/
theorem pathSorts_negative : ¬ (pathSortsDiagram changedDiagram).OriginalRelations :=
  fun h => changedDiagram_not_originalRelations
    ((selectedSheafRelations_iff_of_sorts P (fun v => onlySorts (diagramPresentation P v))
      (defaultDiagramPathTrees P) (onlySorts_closed P _)
      (fun f => nomatch f) (fun f => nomatch f) (fun f => nomatch f)
      (fun i => nomatch i) (fun i => nomatch i) changedDiagram (fun _ s => ⟨s, rfl⟩)).mp h)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
