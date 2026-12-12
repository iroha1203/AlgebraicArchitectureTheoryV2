import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexReadout

/-! # Comparison of the two selected vertex evaluations

## Implementation notes

Project the established naturality square to one vertex. Keep
the full component isomorphism for transport of actual local frames.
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
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "X₀" => MarkedAffineCandidate.evaluate (Sigma.fst (Sigma.snd X))
local notation "X₁" => smLaw (Sigma.fst X) X₀

/-- Theorem 8.6. At this vertex the evaluation of the specified
re-extraction is isomorphic to the actual selected sheaf model. -/
def restrictedVertexIso (R : Σ i, RecordedCandidate smallDecl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    ((F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X)) →
    (recordedVertex (P := Qctx) (same := same) smallDecl v R ≅
      (independentDiagramAtShape (P := Qctx X.1) (same X.1) (X₁).val (X₁).property).obj w) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s
  exact s.hom.val.whole.app w

/-- Theorem 8.6. Read the independent comparison of Definition 8.5
on its original marked diagrams, before restriction. -/
abbrev recordedIndependentArrow (a : RecordedMatrixHom J decl X Y) :=
  letI := G
  letI := M
  ((E).functor.map (show X ⟶ Y from a)).hom.val

local notation "cut" => selectedComparison U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A
local notation "cmp" => restrictedVertexIso U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl v

/-- Theorem 8.6. Every matrix comparison commutes at each vertex
with the two evaluation isomorphisms of the restricted diagrams. -/
theorem restrictedVertexIso_square (R Q : Σ i, RecordedCandidate smallDecl i)
    (a : RecordedMatrixHom J decl X Y) (b : RecordedMatrixHom K smallDecl R Q) :
    letI := G
    letI := H
    letI := M
    letI := N
    ∀ (s : (F).functor.obj R ⟶ (smLocus).obj ((E).functor.obj X))
      (t : (F).functor.obj Q ⟶ (smLocus).obj ((E).functor.obj Y)),
    (F).functor.map (show R ⟶ Q from b) ≫ t =
      s ≫ (smLocus).map ((E).functor.map (show X ⟶ Y from a)) →
    recordedVertexMap K smallDecl v R Q b ≫ (cmp Y Q t).hom =
      (cmp X R s).hom ≫ (cut X.2.1.evaluate Y.2.1.evaluate
        (recordedIndependentArrow J decl X Y a)).whole.hom.app w := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s t sq
  let src := (F).functor.obj R
  let dst := (smLocus).obj ((E).functor.obj Y)
  exact congrArg (fun h : src ⟶ dst => h.hom.val.whole.hom.app w) sq

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
