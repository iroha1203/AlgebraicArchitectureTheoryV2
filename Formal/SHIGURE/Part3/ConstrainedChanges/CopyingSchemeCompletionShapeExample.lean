import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramShapeIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionFixturePoint

/-! # The original Copying selector on the span of both original edges -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport SingletonCompletionSelectorData
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The two branches retain the two actual ordinary edges of the example. -/
abbrev spanShape : WalkingSpan ⥤ WalkingParallelPair :=
  span WalkingParallelPairHom.left WalkingParallelPairHom.right

/-- Use the span unitors with both shapes fully fixed to restrict the Boolean relation display along
the two edges in Theorem 8.12, step 5. -/
private def spanSquare :
    spanShape ⋙ 𝟭 WalkingParallelPair ≅ (𝟭 WalkingSpan) ⋙ spanShape :=
  Functor.rightUnitor spanShape ≪≫ (Functor.leftUnitor spanShape).symm

/-- Restrict the original Copying display to the span while retaining
exactly the original admitted records, evaluations and witnesses. -/
def jointSpanFamily :=
  nativeBasedOriginalDiagramConditionalStrictTransportOnShape anchor
    (choices.copyingContextFamily retained) (choices.copyingContextFamily restricted)
    tests WalkingParallelPair actualContext (𝟭 WalkingParallelPair) diagram (𝟭 WalkingSpan)
    spanShape spanShape spanSquare Function.injective_id
    (data retainedRecords) (data restrictedRecords)
    (parameters originalContext) (witness originalContext) (fiberNatural originalContext)
    (coherent retainedRecords) (coherent restrictedRecords)
    (fun _ _ => parameterHomHEq _ _) (fun {_ _ _} _ _ _ => parameterHomHEq _ _)
    retainedAdmitted restrictedAdmitted (fun {_ _} _ _ _ => trivial)
    (fun {_ _} _ _ _ => trivial) (fun _ _ _ => trivial)
    values values values values
    (evaluatedConstant relationValue) (evaluatedConstant relationValue)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ x => x) (fun {_ _} _ _ => rfl)
    (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intros
      change (_ : Discrete.mk relationValue ⟶ Discrete.mk relationValue) = _
      exact Subsingleton.elim _ _))
    (fun _ => Iso.refl _)

/-- The actual original coefficient/context graph is literally unchanged. -/
theorem jointSpanFamily_sameGraph : jointSpanFamily.1 = jointStrictFamily.1 := rfl

/-- The original true witness belongs to the restricted display's same evaluated source. -/
def spanPositive : sourceFiber jointSpanFamily.1 anchor.base := actualSourcePositive

/-- The second original alpha has the same true witness on that source. -/
def spanFlipped : sourceFiber jointSpanFamily.1 anchor.base := actualSourceFlipped

/-- The nonidentity original comparison lives on the same actual shaped coefficient graph. -/
def spanGamma : sourceHom jointSpanFamily.1 anchor.base spanPositive spanFlipped :=
  actualSourceGamma

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
