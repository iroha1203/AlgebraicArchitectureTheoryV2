import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionComparisonComponents
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalForms

section

/-! # Original semantic records in the ordinary Execution category -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The identity comparison remains the identity after Execution descent. -/
private theorem originalPolynomialExecutionComparison_id (D : SemanticDiagram P R) :
    (originalPolynomialExecutionComparison P (𝟙 D)).hom =
      𝟙 (originalPolynomialExecutionDiagram P D) :=
  NatTrans.ext (funext fun v =>
    (originalPolynomialExecutionComparison_component P (𝟙 D) v).trans
      ((polynomialExecutionVertexTotal P v.as).map_id D))

/-- Composition of original comparisons is preserved on the same Execution
diagram, by the original vertex comparison functors. -/
private theorem originalPolynomialExecutionComparison_comp {D E F : SemanticDiagram P R}
    (a : D ⟶ E) (b : E ⟶ F) :
    (originalPolynomialExecutionComparison P (a ≫ b)).hom =
      (originalPolynomialExecutionComparison P a).hom ≫
        (originalPolynomialExecutionComparison P b).hom :=
  NatTrans.ext (funext fun v =>
    (originalPolynomialExecutionComparison_component P (a ≫ b) v).trans
      (((polynomialExecutionVertexTotal P v.as).map_comp a b).trans
        (congrArg₂ (fun f g => f ≫ g)
          (originalPolynomialExecutionComparison_component P a v)
          (originalPolynomialExecutionComparison_component P b v)).symm))

/-- Read the independent original records and all original comparisons
as actual functors on the genuine Execution category. -/
def originalPolynomialExecutionRecords : SemanticDiagram P R ⥤
    Core (P.shape.Execution ⥤
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) where
  obj D := Core.mk (originalPolynomialExecutionDiagram P D)
  map a := (Core.isoMk (originalPolynomialExecutionComparison P a)).hom
  map_id D := Core.hom_ext (originalPolynomialExecutionComparison_id P D)
  map_comp a b := Core.hom_ext (originalPolynomialExecutionComparison_comp P a b)

/-- The record reader retains each original generator as the same
native total arrow. -/
theorem originalPolynomialExecutionRecords_generator (D : SemanticDiagram P R) (e : P.shape.Edge) :
    ((originalPolynomialExecutionRecords P).obj D).of.map
      ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.2.2.toPath) =
        polynomialNativeTotalH (T := PolynomialTotalTerminals.diagramPolynomialTheory P e.1)
          (W := PolynomialTotalTerminals.diagramPolynomialTheory P e.2.1)
          (P.interpretation e) (D.edge e) :=
  originalPolynomialExecutionDiagram_generator P D e

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original CAN1 arithmetic syntax in the genuine Execution category -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Read an actual generated CAN1 arithmetic record through its independent
semantic record and the ordinary Execution diagram of that record. -/
def originalPolynomialSyntaxRecords : SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ⥤
    Core (P.shape.Execution ⥤
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) :=
  wholeDiagramEvaluation P ⋙ originalPolynomialExecutionRecords P

/-- The original CAN0 quote and CAN1 evaluation give the same genuine
Execution record before attaching the fixed identification. -/
theorem originalPolynomialSyntaxRecords_quote (D : SemanticDiagram P R) :
    (originalPolynomialSyntaxRecords P).obj (wholeDiagramSyntaxObject P D.toCandidate) =
      (originalPolynomialExecutionRecords P).obj D :=
  congrArg (originalPolynomialExecutionRecords P).obj (wholeDiagramSyntaxObject_toCandidate P D)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The checked Execution reader sends a generator to the exact original
arrow used by the native polynomial coefficient comparison. -/
theorem originalPolynomialExecutionGenerator_edgeAtShape
    (D : SemanticDiagram P R) (e : P.shape.Edge) :
    (originalPolynomialExecutionDiagram P D).map
      ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.2.2.toPath) =
        edgeAtShape P P.shape rfl D e :=
  (originalPolynomialExecutionDiagram_generator P D e).trans
    (polynomialExecution_original_generator P D e)

end SHIGURE.ConstrainedChanges
end
end
