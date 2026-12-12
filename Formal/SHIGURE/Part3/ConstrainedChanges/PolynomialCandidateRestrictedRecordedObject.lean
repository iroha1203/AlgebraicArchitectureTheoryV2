import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedMarkedEntries
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidate

/-! # Restriction of the two indexed object families

## Implementation notes

Use the original translation index throughout. On the independent
side no tests or candidate are chosen until the admission proof.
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

/-- Definition 8.5. Retain the prescribed scalar sections at the
names of Construction 7.5 separately for each translation. -/
def restrictedDeclarations (i : I) : OriginalExtraCoordinates (Qctx i) T :=
  selectedPrescribed (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) (decl i)

/-- Theorem 8.6. The supported restriction of the independent
diagram with its own path laws keeps the translation index. -/
def restrictedLawfulObject (i : I) (X : IndependentLawfulObjects (P := P) T i) :
    IndependentLawfulObjects (P := Qctx) T i :=
  ⟨selectedSheafDiagram (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) X.val,
    selectedSheafRelations (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) X.val X.property⟩

/-- Theorem 8.6. The original candidate is evaluated and restricted
and its marked matrices are extracted on its actual original cover,
with the inverse variables recorded by Definition 8.5. -/
def restrictedRecordedObject (i : I) (X : RecordedCandidate decl i) :
    RecordedCandidate (restrictedDeclarations U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport decl) i :=
  ⟨selectedMarkedCandidate (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) X.1,
    selectedMarkedRecords (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) (decl i) X.1 X.2⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
