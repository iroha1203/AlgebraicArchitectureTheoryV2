import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumnsBasis

/-! # Recovering genuine frames on the re-extracted objects

## Implementation notes

The inclusion of selected columns reflects the basis condition.
Transport back through the evaluation isomorphism.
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

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)

local notation "cmp" => restrictedVertexIso U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v
local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
variable {W : Scheme.{u}} (q : W ⟶ T.left) (L : W.Modules)
local notation "pull" => nativePolynomialPullback q
local notation "newV" => recordedVertex (P := Qctx) (same := same) smallDecl v

variable {n : ℕ}
local notation "free" => Marked.freeModuleSheaf W n
local notation "read" => frameAt U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v X q free

/-- Theorem 8.6. A local column whose image is a basis of the
original carrier of Definition 8.5 is a basis before inclusion. -/
theorem frameAt_isIso (R : Σ i, RecordedCandidate smallDecl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    ∀ (s : (F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X))
      (p : Points free ((pull).obj (newV R))),
    IsIso (read R s p).2 → IsIso p.2 := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s p hp
  let u := (pull).mapIso (cmp X R s)
  apply frame_of_map_isIso u p
  exact columnsAtShape_test_frame (P X.1) (U X.1) (trees X.1) (closed X.1)
    (fixedSorts X.1) (fixedTotals X.1) (fixedQuantities X.1)
    (extraSupport X.1) (unitSupport X.1) X.2.1.evaluate.val X.2.1.evaluate.property
    S (same X.1) v q (PolynomialCandidateNativePins.map free u.hom p) hp

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
