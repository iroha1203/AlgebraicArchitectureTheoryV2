import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedFrameAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReflectedFrameAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestSourceFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexMapFrame

/-! # The original matrix on each retained sort

## Implementation notes

The retained source determines the translated target. Compare
in the given local frames on the original common refinement.
The target frame detects a unique matrix even in rank zero.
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

local notation "smFamily" => restrictedRecordedFamily U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "smComponent" => restrictedRecordedAtIndex U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

variable (X Y : Σ i, RecordedCandidate decl i)
local notation "smArrow" => restrictedRecordedArrow U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

variable (a : RecordedMatrixHom J decl X Y)
    (z : (P X.1).shape.Vertex) (r : (X.2.1.comparisonCover Y.2.1).I₀)
    (s : ((P X.1).signature z).SortType)
local notation "R" => MarkedAffineCandidate.comparisonCover (Sigma.fst (Sigma.snd X))
  (Sigma.fst (Sigma.snd Y))
local notation "v" => vertexOfEq (same (Sigma.fst X)) z
local notation "read" => restrictedFrame U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v
local notation "argsRead" => frameAt U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v

/-- Theorem 8.6, steps 4 and 5. On each retained sort the
re-extracted comparison has precisely the original matrix, in the
frames identified by the evaluation comparison of Definition 8.5. -/
theorem restrictedRecordedEntry_iff (hs : Declaration.sort s ∈ (U X.1 z).declarations) :
    let L := Marked.freeModuleSheaf ((R).X r) ((P X.1).rank z s)
    ∃ x y, read X ((R).f r) L x = recordedSource J decl X Y z r s ∧
      read Y ((R).f r) L y = recordedTarget J decl X Y a z r s ∧
      ∀ B, PolynomialCandidateNativePins.map L
        ((nativePolynomialPullback ((R).f r)).map
          (recordedVertexMap K smallDecl v (smFamily X) (smFamily Y) (smArrow X Y a))) x =
        frameAction y B ↔ B = recordedEntry J decl X Y a z r s := by
  intro L
  letI := G
  letI := H
  letI := M
  letI := N
  let h := (smComponent Y).val.hom
  have hp : recordedSource J decl X Y z r s ∈ Set.range (read X ((R).f r) L) := by
    change _ ∈ Set.range (argsRead X ((R).f r) L (smFamily X) (smComponent X).val.hom)
    rw [frameAt_range]
    exact recordedSource_mem_range_testColumns U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J decl X Y z r s hs
  exact reflectedFrameAction
    ((nativePolynomialPullback ((R).f r)).map
      (recordedVertexMap K smallDecl v (smFamily X) (smFamily Y) (smArrow X Y a)))
    ((nativePolynomialPullback ((R).f r)).map (recordedVertexMap J decl v X Y a))
    (read X ((R).f r) L) (read Y ((R).f r) L)
    (frameAt_injective U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl v Y ((R).f r) L (smFamily Y) h)
    (frameAt_action U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl v Y ((R).f r) (smFamily Y) h)
    (restrictedFrame_map U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl v X Y ((R).f r) L a)
    _ _ (recordedTarget_isIso J decl X Y a z r s) hp _
    (recordedVertexMap_frame J decl X Y a z r s)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
