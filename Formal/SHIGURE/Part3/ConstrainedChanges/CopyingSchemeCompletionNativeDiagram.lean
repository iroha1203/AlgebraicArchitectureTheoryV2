import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingBooleanRelationContext
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples

/-! # The original Copying diagram with a noninvertible edge and a nonidentity comparison -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open PrimitiveDiagramCoefficientContextExamples
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The total category in Theorem 8.12, step 2, uses the identity interpretation of the Boolean
presentation and its chosen unit and composition witnesses. -/
abbrev choices := CopyingBooleanRelationContext.choices

/-- The full Boolean context supplies both primitive declarations for the copying example of
Theorem 8.12. -/
abbrev retained := CopyingBooleanRelationContext.retained

/-- The smaller context in Theorem 8.12, step 5, retains only the state sort of the Boolean
presentation. -/
abbrev restricted := CopyingBooleanRelationContext.restricted

/-- For the restriction in Theorem 8.12, step 5, the inclusion follows from the full context
containing every state declaration. -/
theorem restricted_le_retained : restricted ≤ retained :=
  CopyingBooleanRelationContext.restricted_le_retained

/-- The source is the actual selected copying row above the integer scheme. -/
abbrev sourceSemantics :=
  (choices.copyingContextFamily retained).obj (.mk (op CopyingPrimitiveExamples.base))

/-- To build the diagram of Definition 8.11 over `Spec ℤ`, apply the copying functor to models
and maps of the full Boolean theory. -/
abbrev nativeCopied :=
  SHIGURE.Copying.constantCopyingModelFunctor CopyingBooleanRelationContext.oldTheory ℤ

/-- Actual Copying interpretation of the Boolean state and true nullary relation. -/
def copyingModel : CopyingTheory.Models
    CopyingBooleanRelationContext.oldTheory CopyingPrimitiveExamples.base :=
  nativeCopied.obj CopyingBooleanRelationContext.nativeModel

/-- In Theorem 8.12, step 2, the inclusion at the unique theory index places the copied model
and its endomorphisms in the total category. -/
abbrev originalFiber := Pseudofunctor.CoGrothendieck.ι sourceSemantics (Discrete.mk ())

/-- Read the original model into the genuine selected Copying total category. -/
def vertex : TotalCategory sourceSemantics :=
  originalFiber.obj copyingModel

/-- The actual primitive copying edge collapses the two states. -/
def copyingCollapse : copyingModel ⟶ copyingModel :=
  nativeCopied.map CopyingBooleanRelationContext.nativeCollapse

/-- The whole ordinary edge retains the actual primitive copying H. -/
def originalH : vertex ⟶ vertex := originalFiber.map copyingCollapse

/-- The original diagram uses the noninvertible copying map on both ordinary arrows. -/
def diagram : WalkingParallelPair ⥤ TotalCategory sourceSemantics :=
  parallelPair originalH originalH

/-- The fixed identification is the original whole unitor. -/
def completion : DiagramCompletion (𝟭 WalkingParallelPair) diagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) diagram diagram (Functor.leftUnitor diagram)

/-- Read the actual primitive source before performing either change. -/
def primitive : PrimitiveTotalCompletion sourceSemantics (𝟭 WalkingParallelPair) diagram :=
  readPrimitiveTotalCompletion sourceSemantics (𝟭 WalkingParallelPair) diagram completion

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
