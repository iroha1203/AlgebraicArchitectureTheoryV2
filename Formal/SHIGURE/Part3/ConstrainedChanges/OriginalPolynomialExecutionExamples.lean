import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminalExamples

/-! # Original quadratic records in the genuine Execution category -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open GeneralQuadraticExamples FinitePolynomialDiagramComparisonExamples

local notation "records" => originalPolynomialExecutionRecords quadraticSpec
local notation "quotient" => CategoryTheory.Quotient.functor quadraticSpec.shape.NamedRelation

/-- The original quadratic CAN1 quote gives precisely the native Execution
diagram of the same independent record. -/
theorem quadraticExecution_quote :
    (originalPolynomialSyntaxRecords quadraticSpec).obj
      (wholeDiagramSyntaxObject quadraticSpec quadraticSemantic.toCandidate) =
        (records).obj quadraticSemantic :=
  originalPolynomialSyntaxRecords_quote quadraticSpec quadraticSemantic

/-- The actual forward generator and the original simultaneous comparison
commute in the genuine Execution diagram. -/
theorem quadraticExecutionComparison_forward :
    let F := ((records).obj quadraticSemantic).of
    let comparison := ((records).map quadraticComparison).iso.hom
    let vertex := (quotient).obj homEdge.1
    let generator := (quotient).map homEdge.2.2.toPath
    F.map generator ≫ comparison.app vertex = comparison.app vertex ≫ F.map generator :=
  ((records).map quadraticComparison).iso.hom.naturality
    ((quotient).map homEdge.2.2.toPath)

/-- The same genuine Execution diagram satisfies both original marked
inverse equations. -/
theorem quadraticExecution_original_relation (r : quadraticSpec.shape.RelationName) :
    let F := ((records).obj quadraticSemantic).of
    F.map ((quotient).map (quadraticSpec.shape.left r)) =
      F.map ((quotient).map (quadraticSpec.shape.right r)) :=
  congrArg (fun p => ((records).obj quadraticSemantic).of.map p)
    (CategoryTheory.Quotient.sound quadraticSpec.shape.NamedRelation
      (FiniteDiagramPresentation.NamedRelation.named r))

/-- The same quadratic Law excludes the state-doubling raw record from the
independent input type of the native Execution reader. -/
theorem quadraticExecution_rejects_doubled_state :
    ¬ ∃ D : SemanticDiagram quadraticSpec ℤ, D.toCandidate.data = badRaw := by
  rintro ⟨D, doubled⟩
  exact badRaw_not_candidate ⟨D.toCandidate, doubled⟩

end SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
end

noncomputable section
namespace SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialSupportedTerminals.RichProperWholeFixture PolynomialTotalTerminals

/-- The genuine Execution reader keeps the original rich generator's
nonidentity theory translation, as detected by its original nonlinear
quantity on the independently supplied target model. -/
theorem richExecutionGenerator_base_not_identity :
    let e : finiteSpec.shape.Edge := ⟨false, true, OneEdge.step⟩
    let F := ((originalPolynomialExecutionRecords finiteSpec).obj diagram).of
    let generator := (CategoryTheory.Quotient.functor finiteSpec.shape.NamedRelation).map
      e.2.2.toPath
    (F.map generator).base.hom ≠ 𝟙 ActualModelExamples.theory :=
  fun same =>
    original_edge_not_identity
      ((congrArg (fun f : diagramTotalModel diagram false ⟶ diagramTotalModel diagram true =>
        f.base.hom)
          (originalPolynomialExecutionRecords_generator finiteSpec diagram
            ⟨false, true, OneEdge.step⟩)).symm.trans same)

end SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
end
