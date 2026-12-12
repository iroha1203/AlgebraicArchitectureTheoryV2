import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedObject
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEvaluatedMarkedIso

/-! # Comparison at each retained translation index

## Implementation notes

The independent candidate evaluation counit already supplies the
whole marked comparison. Apply it on the source cover using the
retained frames just used to extract the restricted candidate.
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
variable (decl : ∀ i, OriginalExtraCoordinates (P i) T)

variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "K" => indexedContextOriginalDiagramIndex P S same J U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "G" => independentLawfulGroupoid K T
local notation "smRead" => restrictedRecordedObject U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport decl
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Theorem 8.6, step 5. Evaluation after context restriction agrees
up to a whole marked isomorphism with restriction of the evaluated
diagram. The component lies over the identity at the actual index
of Definition 8.5. No faithfulness of the name action is assumed. -/
def restrictedEvaluationAtIndex (i : I) (X : RecordedCandidate decl i) :
    letI := G
    {e : (⟨i, ((smRead) i X).1.evaluate⟩ : Σ j, IndependentLawfulObjects (P := Qctx) T j) ≅
        ⟨i, (smLaw) i X.1.evaluate⟩ //
      e.hom.val.index = 𝟙 i} := by
  letI := G
  let Y := (smLaw) i X.1.evaluate
  let tests := fun r => selectedAffineTest (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
      X.1.evaluate.val (X.1.recordedTests r)
  exact evaluatedMarkedIso K i Y.val Y.property X.1.U tests

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
