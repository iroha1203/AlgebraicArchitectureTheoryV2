import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.NativePrimitiveFixedDiagramExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramDataExamples

/-! # Evaluation of original primitive diagrams in §8.3

The Boolean and tensor packets retain the entire original state map and
fixed identification. Incorrect states fail the defining equations.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory SemanticChanges Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] strictExpandedDiagramRecordsGroupoid

namespace PrimitiveDiagramRecordGate
open PrimitiveDiagramDataExamples SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- The fixed target is generated from D2's original Boolean raw state and its original η/κ Laws. -/
def fixed : WalkingParallelPair ⥤ TotalModel :=
  (parallelData changeTrue).toFunctor (parallel_base_laws _) (parallel_state_laws _)

/-- The nonstrict input keeps the original noninvertible H and nonidentity theory/state α of D2's fixture. -/
def packet : PrimitiveTotalCompletion setTheorySemantics (𝟭 WalkingParallelPair) fixed :=
  ⟨⟨parallelData changeFalse, fun i => TotalEndpointIso.ofIso (parallelOriginalComparison.app i)⟩,
    ⟨parallel_base_laws _, parallel_state_laws _, by
      intro q s f
      apply (TotalComparisonData.square_iff _ _ _).2
      simpa only [totalEndpointIso_ofIso_toHom] using (parallelOriginalComparison.hom.naturality f).symm⟩⟩

/-- The minimal original record is built from the independent D2 packet; no completed diagram or equivalence is an input. -/
def original := primitiveCompletionOriginalRecord setTheorySemantics (𝟭 WalkingParallelPair) fixed packet

/-- The actual D3 hatted display restores the same original raw packet and the same nonidentity fixed α. -/
def display := (restoreOriginalDiagramRecords (𝟭 WalkingParallelPair) fixed
  (primitiveDiagramRecords setTheorySemantics)).obj original

/-- Strictification retains the original raw noninvertible edge, rather than normalizing the record into its strict image. -/
theorem strict_record_edge :
    ((strictifyExpandedDiagramRecords (𝟭 WalkingParallelPair) fixed (primitiveDiagramRecords setTheorySemantics)
      Function.injective_id).obj display).obj.fst.val.state WalkingParallelPairHom.left = changeFalse.fiber := rfl

/-- The D2 original nonidentity theory component of α survives in the one outer fixed identification. -/
theorem original_alpha_theory (i : WalkingParallelPair) :
    (original.iso.hom.iso.hom.app i).base = theorySwap.hom := rfl

/-- The same original wrong state is rejected on the raw record entering the strict hatted display. -/
theorem wrong_state_rejected :
    ¬ (TotalComparisonData.mk comparisons.source comparisons.source).Square
      (display.fst.val.edge WalkingParallelPairHom.left) (display.fst.val.edge WalkingParallelPairHom.left) :=
  parallel_wrong_state

/-- The new raw record property rejects D2's independently supplied bad original state even with all base equations valid. -/
theorem wrong_record_laws : ¬ PrimitiveDiagramRecordLaws setTheorySemantics wrongTotalState := by
  intro law
  exact wrongTotalState_not_laws law.state

/-- The actual native tensor fixture uses the same α-free original-record constructor and its internally proved native classifier. -/
def tensorOriginal :=
  nativePrimitiveDiagramOriginalRecord
    (tensorDiagramSemantics ℚ PrimitiveTensorDiagramExamples.scalars) TensorTheory.PredicateExamples.theory
    _ (tensorFixedNativeHomEquiv ℚ PrimitiveTensorDiagramExamples.scalars TensorTheory.PredicateExamples.theory)
    _ _ NativeFixedTensorExamples.packet

/-- The original noninvertible linear H is read back whole after entering the actual tensor total row and removing its actual unit. -/
theorem tensorOriginal_edge :
    (tensorFixedNativeHomEquiv ℚ PrimitiveTensorDiagramExamples.scalars TensorTheory.PredicateExamples.theory _ _).symm
      (tensorOriginal.fst.val.state WalkingParallelPairHom.left ≫
        ((tensorDiagramSemantics ℚ PrimitiveTensorDiagramExamples.scalars).mapId
          (.mk (op TensorTheory.PredicateExamples.theory))).hom.toNatTrans.app
            (NativeFixedTensorExamples.packet.val.vertex WalkingParallelPair.one)) =
      NativeFixedTensorExamples.packet.val.edge WalkingParallelPairHom.left :=
  nativePrimitiveDiagramOriginalRecord_edge
    (tensorDiagramSemantics ℚ PrimitiveTensorDiagramExamples.scalars) TensorTheory.PredicateExamples.theory
    _ (tensorFixedNativeHomEquiv ℚ PrimitiveTensorDiagramExamples.scalars TensorTheory.PredicateExamples.theory)
    _ _ NativeFixedTensorExamples.packet WalkingParallelPairHom.left

end PrimitiveDiagramRecordGate
end SHIGURE.ConstrainedChanges
