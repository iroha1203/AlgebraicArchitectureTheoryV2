import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingShapeRetainedStateFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramShapeIntegration

/-! # The same original and restricted Copying families with actual retained-state evaluation -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges
open NativeDecoratedTransport SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Restrict along the actual two retained branches of the original parallel diagram. -/
abbrev retainedStateSpanShape : WalkingSpan ⥤ WalkingParallelPair :=
  span WalkingParallelPairHom.left WalkingParallelPairHom.right

private def retainedStateSpanSquare :
    retainedStateSpanShape ⋙ 𝟭 WalkingParallelPair ≅ (𝟭 WalkingSpan) ⋙ retainedStateSpanShape :=
  Functor.rightUnitor retainedStateSpanShape ≪≫ (Functor.leftUnitor retainedStateSpanShape).symm

set_option cleanup.letToHave false in
/-- Both span branches retain the original H/alpha and the same kept-state evaluation. -/
def jointRetainedStateSpanFamily :=
  nativeBasedOriginalDiagramConditionalStrictTransportOnShape anchor
    (choices.copyingContextFamily retained) (choices.copyingContextFamily restricted)
    tests WalkingParallelPair actualContext (𝟭 WalkingParallelPair) diagram (𝟭 WalkingSpan)
    retainedStateSpanShape retainedStateSpanShape retainedStateSpanSquare Function.injective_id
    (data retainedRecords) (data restrictedRecords)
    (parameters originalContext) (witness originalContext) (fiberNatural originalContext)
    (coherent retainedRecords) (coherent restrictedRecords)
    (fun _ _ => parameterHomHEq _ _) (fun {_ _ _} _ _ _ => parameterHomHEq _ _)
    retainedAdmitted restrictedAdmitted (fun {_ _} _ _ _ => trivial)
    (fun {_ _} _ _ _ => trivial) (fun _ _ _ => trivial)
    values values values values
    retainedFixedStateEvaluation restrictedFixedStateEvaluation
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun S => NatIso.ofComponents
      (fun _ => eqToIso (congrArg Discrete.mk
        ((retainedStateValue_true S).trans (restrictedStateValue_true S).symm)))
      (by
        intros
        change (_ : Discrete.mk (retainedStateValue S) ⟶ Discrete.mk (restrictedStateValue S)) = _
        exact Subsingleton.elim _ _))
    (fun _ => Iso.refl _)
end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
