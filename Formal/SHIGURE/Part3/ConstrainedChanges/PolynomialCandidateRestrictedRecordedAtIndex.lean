import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedIndexTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedEvaluationAtIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixLocus

/-! # Lifting the original restriction comparison into the admitted locus

## Implementation notes

The comparison is already known on the independent diagrams.
Fullness keeps its action on translations unchanged.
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
local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid K T
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl

local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid K smallDecl
local notation "E" => recordedMatrixLocusEquivalence J decl
local notation "F" => recordedMatrixLocusEquivalence K smallDecl
local notation "smObj" => restrictedRecordedObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "smLocus" => restrictedLocus U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

/-- The objects for the matrix action of Theorem 8.6 are the
specified re-extractions in the corresponding original fibers. -/
def restrictedRecordedFamily (X : Σ i, RecordedCandidate decl i) :
    Σ i, RecordedCandidate smallDecl i :=
  ⟨X.1, smObj X.1 X.2⟩

local notation "smFamily" => restrictedRecordedFamily U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl

/-- Theorem 8.6. The evaluation isomorphism of Definition 8.5 on
the supported locus still lies over the actual identity translation. -/
def restrictedRecordedAtIndex (X : Σ i, RecordedCandidate decl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    {e : (F).functor.obj (smFamily X) ≅ (smLocus).obj ((E).functor.obj X) //
      e.hom.hom.val.index = 𝟙 X.1} := by
  letI := G
  letI := H
  letI := M
  letI := N
  let iso := restrictedEvaluationAtIndex U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport decl J A X.1 X.2
  let left := (F).functor.obj (smFamily X)
  let right := (smLocus).obj ((E).functor.obj X)
  exact liftMarkedIndex K smallDecl left right (𝟙 X.1) iso

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
