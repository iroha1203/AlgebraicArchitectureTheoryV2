import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedEntry
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedFrameBasis
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedEntryProduct

/-! # The retained GL entries in actual bases

## Implementation notes

The two preimages of the original frames are again frames.
Consequently the entry equation computes the matrix of the
restricted arrow in genuine bases, not merely a test on vectors.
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

/-- Theorem 8.6, steps 4 and 5. On each retained sort the
re-extracted comparison has precisely the original matrix, in the
frames identified by the evaluation comparison of Definition 8.5. -/
theorem restrictedRecordedEntry_bases (hs : Declaration.sort s ∈ (U X.1 z).declarations) :
    let L := Marked.freeModuleSheaf ((R).X r) ((P X.1).rank z s)
    ∃ x y, read X ((R).f r) L x = recordedSource J decl X Y z r s ∧
      read Y ((R).f r) L y = recordedTarget J decl X Y a z r s ∧
      IsIso x.2 ∧ IsIso y.2 ∧ ∀ B, PolynomialCandidateNativePins.map L
        ((nativePolynomialPullback ((R).f r)).map
          (recordedVertexMap K smallDecl v (smFamily X) (smFamily Y) (smArrow X Y a))) x =
        frameAction y B ↔ B = recordedEntry J decl X Y a z r s := by
  intro L
  letI := G
  letI := H
  letI := M
  letI := N
  obtain ⟨x,y,hx,hy,act⟩ := restrictedRecordedEntry_iff U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl
    X Y a z r s hs
  refine ⟨x,y,hx,hy,?_,?_,act⟩
  · have e : IsIso (read X ((R).f r) L x).2 := by
      rw [hx]
      exact recordedSource_isIso J decl X Y z r s
    exact frameAt_isIso U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl v X ((R).f r)
      (smFamily X) (smComponent X).val.hom x e
  have e : IsIso (read Y ((R).f r) L y).2 := by
    rw [hy]
    exact recordedTarget_isIso J decl X Y a z r s
  exact frameAt_isIso U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl v Y ((R).f r)
    (smFamily Y) (smComponent Y).val.hom y e

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
