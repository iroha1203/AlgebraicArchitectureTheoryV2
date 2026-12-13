import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumnsAtShape
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedSheafColumns
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedIndexedFrame

/-! # The source frame on retained sorts

## Implementation notes

Transport a column along the common shape before specializing to
the actual chart on which the two recorded candidates are compared.
This retains the given source frame even when it exists only locally.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams
open RealizationFamilies PolynomialCandidateNativePins

section Vertex

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (es : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (us : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    {T : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us

local notation "Ds" => selectedSheafDiagram P U trees closed fs ft fq es us D
variable (law : D.OriginalRelations) (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (z : P.shape.Vertex) {Y : Scheme.{u}} (q : Y ⟶ T.left) {n : ℕ}
local notation "smallLaw" => selectedSheafRelations P U trees closed fs ft fq es us D law
local notation "L" => Marked.freeModuleSheaf Y n

/-- Source calculation for Theorem 8.6, step 5. A retained sort from Construction 7.5 lets the
pulled column be relabelled at the common vertex using its ambient name. -/
theorem columnsAtShape_test_source (s : Selected.SortName (U z))
    (x : L ⟶ (Scheme.Modules.pullback q).obj ((D.model z).str.carrier s.val)) :
    testColumns q (fun M => columnsAtShape P U trees closed fs ft fq es us D law S same
      (vertexOfEq same z) M) L
      (relabelColumns q (independentDiagramAtShape_vertex (P := Qctx) same Ds smallLaw z)
        ⟨s, x⟩) =
    relabelColumns q (independentDiagramAtShape_vertex same D law z) ⟨s.val, x⟩ := by
  cases same
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  exact selectedNativeColumn_test P U D q L z s x

end Vertex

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
  [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
  (J : OriginalDiagramIndex P S same)
  (decl : ∀ i, OriginalExtraCoordinates (P i) T)
  (X Y : Σ i, RecordedCandidate decl i)
  (z : (P X.1).shape.Vertex) (r : (X.2.1.comparisonCover Y.2.1).I₀)
  (s : ((P X.1).signature z).SortType)

local notation "R" => MarkedAffineCandidate.comparisonCover (Sigma.fst (Sigma.snd X))
  (Sigma.fst (Sigma.snd Y))
local notation "cols" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Theorem 8.6, step 5. The source frame of Definition 8.5 on the
original comparison cover lifts to the restricted independent diagram
whenever Construction 7.5 retains its sort. -/
theorem recordedSource_mem_range_testColumns
    (hs : Declaration.sort s ∈ (U X.1 z).declarations) :
    recordedSource J decl X Y z r s ∈ Set.range
      (testColumns ((R).f r) (cols X.2.1.evaluate (vertexOfEq (same X.1) z))
        (Marked.freeModuleSheaf ((R).X r) ((P X.1).rank z s))) :=
  ⟨_, columnsAtShape_test_source (P X.1) (U X.1) (trees X.1) (closed X.1)
    (fixedSorts X.1) (fixedTotals X.1) (fixedQuantities X.1) (extraSupport X.1)
    (unitSupport X.1) X.2.1.evaluate.val X.2.1.evaluate.property S (same X.1) z
    ((R).f r) ⟨s, hs⟩ (X.2.1.sourceFrame Y.2.1 z r s).hom⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
