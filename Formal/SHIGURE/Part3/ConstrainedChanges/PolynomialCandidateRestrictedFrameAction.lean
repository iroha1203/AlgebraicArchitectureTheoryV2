import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumnsIso

/-! # Frames on the two sides of a supported restriction

## Implementation notes

Use the specified evaluation isomorphism to read local columns
in the original diagram. The image and action do not require a
choice of global basis.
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
local notation "inc" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "cmp" => restrictedVertexIso U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v
local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
variable {W : Scheme.{u}} (q : W ⟶ T.left) (L : W.Modules)
local notation "pull" => nativePolynomialPullback q
local notation "newV" => recordedVertex (P := Qctx) (same := same) smallDecl v

local notation "read" => frameAt U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v X q

/-- Theorem 8.6. Reading local frames after re-extraction keeps
exactly the selected columns of Definition 8.5. -/
theorem frameAt_range (R : Σ i, RecordedCandidate smallDecl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    ∀ s : (F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X),
    Set.range (read L R s) = Set.range (testColumns q (inc X.2.1.evaluate v) L) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s
  let u := cmp X R s
  exact range_throughIso ((pull).mapIso u) L (testColumns q (inc X.2.1.evaluate v) L)

/-- Theorem 8.6. The original diagram distinguishes any two
different local columns in the re-extracted candidate. -/
theorem frameAt_injective (R : Σ i, RecordedCandidate smallDecl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    ∀ s : (F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X),
    Function.Injective (read L R s) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s
  let u := cmp X R s
  exact injective_throughIso ((pull).mapIso u) L (testColumns q (inc X.2.1.evaluate v) L)
    (indexedSheafColumns_test_injective (same := same) U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport X.2.1.evaluate v q L)

variable {n : ℕ}
local notation "free" => Marked.freeModuleSheaf W n

/-- Theorem 8.6. Reading the selected frames preserves all changes
of local basis in Definition 8.5. -/
theorem frameAt_action (R : Σ i, RecordedCandidate smallDecl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    ∀ s : (F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X),
    ∀ (p : Points free ((pull).obj (newV R))) (g : Matrix.GeneralLinearGroup (Fin n) Γ(W, ⊤)),
    read free R s (frameAction p g) = frameAction (read free R s p) g := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s
  let u := cmp X R s
  intro p g
  let j := testColumns q (inc X.2.1.evaluate v) free
  exact (congrArg j (frameAction_map ((pull).map u.hom) p g)).trans
    (testColumns_action q (inc X.2.1.evaluate v) _ g)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
