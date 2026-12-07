import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramFamilyIntegration

/-! # A named application of the original based completion compiler -/

universe r hr j hj k hk a ha b hb w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type r} [Category.{hr} B] (anchor : CompletionCoefficientAnchor B)
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))
  {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj
    (.mk anchor.base)) (hinj : Function.Injective ι.obj)

/-- Retain the exact original coefficient-indexed admission, evaluation
and selector telescope before specializing the coefficient category. -/
def BasedCompletionSelectorResult : Type _ :=
  type_of% (nativeBasedOriginalDiagramConditionalStrictTransport
    anchor familyV familyU tests J native ι fixed hinj)

/-- Compile the original joint family using the same native point, witnesses
and strictification through the two actual completion groupoids. -/
def basedCompletionSelectorApplication :
    BasedCompletionSelectorResult anchor familyV familyU tests J native ι fixed hinj :=
  nativeBasedOriginalDiagramConditionalStrictTransport
    anchor familyV familyU tests J native ι fixed hinj

end SHIGURE.ConstrainedChanges
end
