import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramNativeModes
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomExamples
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Closed-fixed projection and copying diagrams for §8.3

The projection recovers a noninvertible edge of the original completion.
The copying model tests both a lawful collapse and an incorrect identity.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite AlgebraicGeometry

namespace PrimitiveDiagramNativeExamples

/-- The actual closed-fixed semantic action on the original Bool fixed reduct. -/
abbrev fixedSemantics := ClosedFixedTheory.actualTheorySemantics NameOnlyBasicExamples.fixedData

/-- The independently supplied proper-domain source in the actual total category. -/
def projectionSource : TotalCategory fixedSemantics :=
  ⟨LiteralMixedPartialExamples.endpointTheory, LiteralMixedPartialExamples.source⟩

/-- The independently supplied target retains the original target observation. -/
def projectionTarget : TotalCategory fixedSemantics :=
  ⟨LiteralMixedPartialExamples.endpointTheory, LiteralMixedPartialExamples.target true false id⟩

/-- The original noninvertible H is used as an actual total arrow, with its original quotient translation. -/
def projectionChange : projectionSource ⟶ projectionTarget :=
  ⟨LiteralMixedLawExamples.arrow, LiteralMixedFixedHomExamples.projectionHom⟩

/-- Actual totalization does not replace the noninvertible H by an endpoint isomorphism. -/
theorem projectionChange_not_isIso : ¬ IsIso projectionChange := by
  intro h
  exact LiteralMixedFixedHomExamples.projection_not_isIso
    ((total_isIso_iff fixedSemantics projectionChange).1 h).2

/-- A genuine ordinary parallel diagram is generated from the same independent source, target and H. -/
def projectionDiagram : WalkingParallelPair ⥤ TotalCategory fixedSemantics :=
  parallelPair projectionChange projectionChange

/-- A completion of the full fixed diagram is generated internally from the original noninvertible change. -/
def projectionCompletion : DiagramCompletion (𝟭 WalkingParallelPair) projectionDiagram :=
  diagramCompletionObj (𝟭 WalkingParallelPair) projectionDiagram projectionDiagram
    (CategoryTheory.Functor.leftUnitor projectionDiagram)

/-- The primitive inverse reads every original theory, native model, H and fixed γ/state from that actual object. -/
def projectionPrimitive : PrimitiveTotalCompletion fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram :=
  readPrimitiveTotalCompletion fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram projectionCompletion

/-- Whole-object recovery restores the fixed identification as well as every ordinary edge of the same model. -/
theorem projection_whole_recovery :
    lawfulPrimitiveTotalCompletionEval fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram projectionPrimitive =
      projectionCompletion :=
  evaluate_readPrimitiveTotalCompletion fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram projectionCompletion

/-- The recovered original edge is literally the same noninvertible native H, with no choice of representative. -/
theorem projection_edge_recovery :
    projectionPrimitive.val.diagram.edge WalkingParallelPairHom.left = projectionChange := rfl

/-- The generated diagram still contains the original noninvertible edge after the full primitive reader. -/
theorem projection_primitive_edge_not_isIso :
    ¬ IsIso (projectionPrimitive.val.diagram.edge WalkingParallelPairHom.left) :=
  projectionChange_not_isIso

/-- Every actual comparison between completions of this concrete model survives both inverse functors whole. -/
theorem projection_all_actual_comparisons
    {A B : DiagramCompletion (𝟭 WalkingParallelPair) projectionDiagram} (h : A ⟶ B) :
    let e := primitiveTotalDiagramEvaluationEquivalence fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram
    (e.counitIso.app A).inv ≫ e.functor.map (e.inverse.map h) ≫ (e.counitIso.app B).hom = h :=
  diagramEquivalence_actual_hom_roundtrip
    (primitiveTotalDiagramEvaluationEquivalence fixedSemantics (𝟭 WalkingParallelPair) projectionDiagram) h

/-- The concrete copying positive map is recovered as the entire original primitive sheaf map. -/
theorem copying_original_H_recovery :
    CopyingTheory.PrimitiveModelMap.ofModelHom CopyingPrimitiveExamples.positive.toModelHom =
      CopyingPrimitiveExamples.positive :=
  CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom CopyingPrimitiveExamples.positive

/-- The same native copying H has noninjective state sections, so ordinary edges cannot be confined to isomorphisms. -/
theorem copying_original_H_noninjective :
    ¬ Function.Injective ((CopyingPrimitiveExamples.positive.val false).val.app
      (op (Over.mk (𝟙 CopyingPrimitiveExamples.base)))) :=
  CopyingPrimitiveExamples.positive_state_not_injective

/-- Independent lawful copying vertices do not make the incorrect identity H preserve the original proper domain. -/
theorem copying_wrong_original_H :
    ¬ CopyingTheory.TranslatedPreserves (Interpretation.identity PrimitiveComparisonExamples.theory)
      (CopyingPrimitiveExamples.endpoint false true) (CopyingPrimitiveExamples.endpoint false false)
      (fun _s => SHIGURE.Copying.constantCarrierMap CopyingPrimitiveExamples.base (id : Bool → Bool)) :=
  CopyingPrimitiveExamples.identity_domain_fails

end PrimitiveDiagramNativeExamples
end SHIGURE.ConstrainedChanges
