import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialExecutionRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramComparisonExamples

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
