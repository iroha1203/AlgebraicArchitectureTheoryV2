import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramFamilyIntegration

/-! # The original native completion selector compiler at abstract modes -/

universe r j hj k hk a ha b hb w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {R : Type r} [CommRing R]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : CommAlgCat.{r} R ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))
  {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj
    (.mk (CommAlgCat.of R R))) (hinj : Function.Injective ι.obj)

/-- Name the exact original witness and selector telescope before
substituting the native coefficient and context action for a mode. -/
def NativeCompletionSelectorResult : Type _ :=
  type_of% (nativeTestedOriginalDiagramConditionalStrictTransport
    familyV familyU tests J native ι fixed hinj)

/-- Keep the original endpoint comparison and both actual strictification
equivalences, with the complete original witness and selector telescope. -/
def nativeCompletionSelectorApplication :
    NativeCompletionSelectorResult familyV familyU tests J native ι fixed hinj :=
  nativeTestedOriginalDiagramConditionalStrictTransport
    familyV familyU tests J native ι fixed hinj

end SHIGURE.ConstrainedChanges
end
