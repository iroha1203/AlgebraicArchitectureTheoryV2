import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateThroughVertexSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedVertexIso
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparisonTest

/-! # Including the actual re-extracted frames in a test

## Implementation notes

First identify the evaluated diagram with the selected one.
Then read the retained local columns, without extending any frame
to the whole scheme.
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

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v
local notation "inc" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "smArrow" => restrictedRecordedArrow U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

local notation "cmp" => restrictedVertexIso U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v
local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
variable {W : Scheme.{u}} (q : W ⟶ T.left) (L : W.Modules)
local notation "pull" => nativePolynomialPullback q
local notation "old" => recordedVertex (same := same) decl v
local notation "newV" => recordedVertex (P := Qctx) (same := same) smallDecl v

/-- Theorem 8.6. Compare a local column after re-extraction with
a column of the original marked diagram of Definition 8.5. -/
def frameAt (R : Σ i, RecordedCandidate smallDecl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    ((F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X)) →
    Points L ((pull).obj (newV R)) → Points L ((pull).obj (old X)) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s
  let iso := cmp X R s
  exact testColumns q (inc X.2.1.evaluate v) L ∘
    PolynomialCandidateNativePins.map L ((pull).map iso.hom)

local notation "atFrame" => frameAt U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v

/-- Theorem 8.6. Use the specified comparison to the restriction
on the original cover in order to read the selected local frame. -/
abbrev restrictedFrame :=
  letI := G
  letI := H
  letI := M
  letI := N
  atFrame X q L (smFamily X) (smComponent X).val.hom

/-- Definition 8.5. The original action before re-extraction is
the same at every local frame on a possibly nonaffine test. -/
theorem recordedIndependentArrow_test (a : RecordedMatrixHom J decl X Y)
    (p : Points L ((pull).obj ((independentDiagramAtShape (P := Qctx X.1)
      (same X.1) (Subtype.val (smLaw X.1 X.2.1.evaluate))
      (Subtype.property (smLaw X.1 X.2.1.evaluate))).obj w))) :
    testColumns q (inc Y.2.1.evaluate v) L (PolynomialCandidateNativePins.map L
      ((pull).map ((selectedComparison U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport J A X.2.1.evaluate Y.2.1.evaluate
        (recordedIndependentArrow J decl X Y a)).whole.hom.app w)) p) =
    PolynomialCandidateNativePins.map L ((pull).map (recordedVertexMap J decl v X Y a))
      (testColumns q (inc X.2.1.evaluate v) L p) := by
  exact selectedComparison_test U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A
    X.2.1.evaluate Y.2.1.evaluate v q L (recordedIndependentArrow J decl X Y a) p

/-- Theorem 8.6. Read a square of two evaluated vertices in
arbitrary presentations before specializing to re-extractions. -/
private theorem frame_square (R Q : Σ i, RecordedCandidate smallDecl i)
    (a : RecordedMatrixHom J decl X Y) (b : RecordedMatrixHom K smallDecl R Q) :
    letI := G
    letI := H
    letI := M
    letI := N
    ∀ (s : (F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X))
      (t : (F).functor.obj Q ⟶ (smLocus).obj ((E).functor.obj Y)),
    (F).functor.map (show R ⟶ Q from b) ≫ t =
      s ≫ (smLocus).map ((E).functor.map (show X ⟶ Y from a)) →
    ∀ p : Points L ((pull).obj (newV R)),
    atFrame Y q L Q t
      (PolynomialCandidateNativePins.map L ((pull).map (recordedVertexMap K smallDecl v R Q b)) p) =
    PolynomialCandidateNativePins.map L ((pull).map (recordedVertexMap J decl v X Y a))
      (atFrame X q L R s p) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s t e p
  have sq := restrictedVertexIso_square U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl v X Y R Q a b s t e
  exact throughVertexSquare q (cmp X R s) (cmp Y Q t)
    (recordedVertexMap K smallDecl v R Q b)
    ((selectedComparison U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A X.2.1.evaluate Y.2.1.evaluate
        (recordedIndependentArrow J decl X Y a)).whole.hom.app w)
    (recordedVertexMap J decl v X Y a) sq L
    (testColumns q (inc X.2.1.evaluate v) L) (testColumns q (inc Y.2.1.evaluate v) L)
    (recordedIndependentArrow_test U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl v X Y q L a) p

/-- Theorem 8.6. The comparison of Definition 8.5 on the actual
re-extracted objects agrees on every original retained column. -/
theorem restrictedFrame_map (a : RecordedMatrixHom J decl X Y)
    (p : Points L ((pull).obj (newV (smFamily X)))) :
    restrictedFrame U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl v Y q L
      (PolynomialCandidateNativePins.map L ((pull).map
        (recordedVertexMap K smallDecl v (smFamily X) (smFamily Y) (smArrow X Y a))) p) =
    PolynomialCandidateNativePins.map L ((pull).map (recordedVertexMap J decl v X Y a))
      (restrictedFrame U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport J A decl v X q L p) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact frame_square U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl v X Y q L
    (smFamily X) (smFamily Y) a (smArrow X Y a) (smComponent X).val.hom
    (smComponent Y).val.hom (restrictedRecordedArrow_square U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl X Y a) p

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
