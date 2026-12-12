import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedArrow

/-! # The actual translation after re-extraction

## Implementation notes

Project the equation for the independent comparisons onto the
index groupoid. This also detects arrows invisible on columns.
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
local notation "smLocus" => restrictedLocus U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

local notation "smFamily" => restrictedRecordedFamily U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "smComponent" => restrictedRecordedAtIndex U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

/-- Theorem 8.6. The recovered matrix map has exactly the original
index even if the action on all selected columns is trivial. -/
theorem restrictedRecorded_index (X Y : Σ i, RecordedCandidate decl i)
    (a : RecordedMatrixHom J decl X Y) :
    (restrictedRecordedArrow U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl X Y a).1 = a.1 := by
  letI := G
  letI := H
  letI := M
  letI := N
  let b := restrictedRecordedArrow U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl X Y a
  let source := (F).functor.obj (smFamily X)
  let dest := (smLocus).obj ((E).functor.obj Y)
  have natural := restrictedRecordedArrow_square U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl X Y a
  have eqn := congrArg (fun h : source ⟶ dest => h.hom.val.index) natural
  have lhs := recordedMatrixLocus_index K smallDecl (smFamily X) (smFamily Y) b
  have rhs := recordedMatrixLocus_index J decl X Y a
  refine lhs.symm.trans (Eq.trans ?_ rhs)
  exact markedIndex_of_square eqn (smComponent X).property (smComponent Y).property

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
