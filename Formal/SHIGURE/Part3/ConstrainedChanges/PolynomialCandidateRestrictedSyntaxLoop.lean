import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedSyntax
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuotedChangeLoop

/-! # Nonidentity translations survive support restriction

## Implementation notes

Read the matrix comparison on the actual retained charts.
Use the same two quotation squares as for coefficient changes.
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
local notation "F" => recordedMatrixLocusEquivalence K smallDecl

local notation "smFamily" => restrictedRecordedFamily U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "res" => restrictedRecorded U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl
local notation "act" => restrictedSyntax U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

/-- Theorem 8.6. Support restriction of the recorded comparison
cannot identify a nonidentity translation with the identity. -/
theorem restrictedLoop_nonidentity (X : Σ i, RecordedCandidate decl i)
    (m : RecordedMatrixHom J decl X X) (h : m.1 ≠ 𝟙 X.1) :
    letI := M
    letI := N
    (res).map m ≠ 𝟙 _ := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro he
  let Y := smFamily X
  let b := restrictedRecordedArrow U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl X X m
  have r := recordedMatrixLocus_index K smallDecl Y Y b
  have e := (congrArg (fun t : Y ⟶ Y => (F).functor.map t) he).trans ((F).functor.map_id Y)
  have s := congrArg (fun t : (F).functor.obj Y ⟶ (F).functor.obj Y => t.hom.val.index) e
  have keep := restrictedRecorded_index U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl X X m
  exact h (keep.symm.trans (r.symm.trans s))

/-- Theorem 8.6. The generated comparison word after restriction
retains this distinction even for a trivial action on the data. -/
theorem restrictedSyntax_nonidentity (X : Σ i, RecordedCandidate decl i)
    (m : RecordedMatrixHom J decl X X) (h : m.1 ≠ 𝟙 X.1) :
    letI := M
    (act).map ((framedRestoration J decl).map m) ≠ 𝟙 _ := by
  letI := M
  letI := N
  have keep := quotedChange_nonidentity (A := Σ i, RecordedCandidate decl i)
    (B := FramedSyntax J decl) (C := Σ i, RecordedCandidate smallDecl i)
    (D := FramedSyntax K smallDecl) (a := X)
    (framedRestoration J decl) (framedNormalForm J decl)
    (framedRestorationIso J decl) (framedRestoration K smallDecl) (framedNormalForm K smallDecl)
    (framedRestorationIso K smallDecl) res act rfl m
    (restrictedLoop_nonidentity U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl X m h)
  intro e
  exact keep e

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
