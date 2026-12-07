import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialStrictRecords

section

/-! # Whole context comparison for the original Execution record readers -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialSupportedTerminals

section OriginalContextRecords
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "syntaxContext" => diagramContextSyntaxFunctor (R := R) P U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "nativeContext" => diagramContextFunctor (R := R) P U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- On the original generated arithmetic records, supported context
restriction commutes with native evaluation and the actual Execution reader.
The comparison applies to every original generated arrow. -/
def originalPolynomialContextExecutionEvaluationIso :
    syntaxContext ⋙ originalPolynomialSyntaxRecords Cspec ≅
      wholeDiagramEvaluation P ⋙ (nativeContext ⋙ originalPolynomialExecutionRecords Cspec) :=
  (Functor.associator syntaxContext (wholeDiagramEvaluation Cspec)
    (originalPolynomialExecutionRecords Cspec)).symm ≪≫
      Functor.isoWhiskerRight
        (diagramContextNativeEvaluationIso (R := R) P U trees closed
          fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
        (originalPolynomialExecutionRecords Cspec) ≪≫
          Functor.associator (wholeDiagramEvaluation P) nativeContext
            (originalPolynomialExecutionRecords Cspec)

end OriginalContextRecords
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Whole supported-context comparison on all original strict H/V records -/

universe u v hv ev
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialSupportedTerminals
attribute [local instance] strictExpandedDiagramRecordsGroupoid

section OriginalContextRecords
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "syntaxContext" => diagramContextSyntaxFunctor (R := R) P U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "nativeContext" => diagramContextFunctor (R := R) P U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "contextComparison" => originalPolynomialContextExecutionEvaluationIso
  (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

variable {K : Type v} [Category.{hv} K] (ι : K ⥤ P.shape.Execution)
  (fixed : K ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))
  {E : Type ev}
  (evaluation :
    OriginalDiagramRecordFiber ι fixed (originalPolynomialExecutionRecords P) ⥤ Discrete E)
  (V : Set E) (hinj : Function.Injective ι.obj)

/-- Every strict H/V comparison reads the very same whole context
comparison in the recovered native records. Both sides act on the actual
supported Execution diagrams, including their ordinary native arrows. -/
theorem originalPolynomialStrictContextExecution_naturality
    {x y : EvaluatedFiber
      ((IsStrictExpandedDiagram ι fixed (originalPolynomialSyntaxRecords P)).ι ⋙
        expandedDiagramEvaluation ι fixed (originalPolynomialSyntaxRecords P)
          (originalPolynomialRecordEvaluation P ι fixed ⋙ evaluation)) V}
    (f : x ⟶ y) :
    (syntaxContext ⋙ originalPolynomialSyntaxRecords Cspec).map f.fst.hom.fst ≫
      (contextComparison).hom.app y.fst.obj.fst =
        (contextComparison).hom.app x.fst.obj.fst ≫
          (nativeContext ⋙ originalPolynomialExecutionRecords Cspec).map
            ((originalPolynomialStrictSyntaxNativeEquivalence P ι fixed evaluation V
              hinj).functor.map f).fst.hom.fst :=
  ((contextComparison).hom.naturality f.fst.hom.fst).trans
    (congrArg (fun g => (contextComparison).hom.app x.fst.obj.fst ≫
        (nativeContext ⋙ originalPolynomialExecutionRecords Cspec).map g)
      (originalPolynomialStrictSyntaxNative_map_record P ι fixed evaluation V hinj f).symm)

end OriginalContextRecords
end SHIGURE.ConstrainedChanges
end

end
