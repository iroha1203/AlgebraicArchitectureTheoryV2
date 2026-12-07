import Formal.SHIGURE.Part3.ConstrainedChanges.NativeCompletionSelectorApplication
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange

/-! # Original tensor completions with their original selectors -/

universe u d hd x j hj k hk
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k₀ : Type u} [CommRing k₀] {I : Type d} [Category.{hd} I]
  {D : TensorTheory.ChosenInterpretations k₀ I}
  (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)

/-- Read the original Tensor model rows over every coefficient algebra. -/
private def tensorCompletionFamily (V : TensorTheory.ChosenContextFamily A) :=
  TensorTheory.chosenFullCoefficientFamily A V

/-- Give the identity reindexing on the full category of coefficient tests. -/
private def tensorCompletionTests : CommAlgCat.{u} k₀ ⥤ CommAlgCat.{u} k₀ :=
  𝟭 (CommAlgCat.{u} k₀)

variable {U V : TensorTheory.ChosenContextFamily A}

/-- Use the native Tensor context and coefficient comparison for these rows. -/
private def tensorCompletionContext (inside : U ≤ V) :
    FamilyComparison
      ((tensorCompletionTests (k₀ := k₀)).toPseudoFunctor.comp
        (totalCoefficientFamily (tensorCompletionFamily A V)))
      ((tensorCompletionTests (k₀ := k₀)).toPseudoFunctor.comp
        (totalCoefficientFamily (tensorCompletionFamily A U))) :=
  FamilyComparison.baseReindex (tensorCompletionTests (k₀ := k₀))
    (tensorContextJointComparison A inside)

variable (inside : U ≤ V)
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ ((tensorCompletionTests (k₀ := k₀)).toPseudoFunctor.comp
    (totalCoefficientFamily (tensorCompletionFamily A V))).obj (.mk (CommAlgCat.of k₀ k₀)))
  (hinj : Function.Injective ι.obj)

/-- Over all original tensor test algebras, use the existing chosen
coefficient and context comparison on the same original primitive completion. -/
def tensorOriginalDiagramConditionalStrictTransport :
    NativeCompletionSelectorResult (tensorCompletionFamily A V) (tensorCompletionFamily A U)
      (tensorCompletionTests (k₀ := k₀)) J (tensorCompletionContext A inside) ι fixed hinj :=
  nativeCompletionSelectorApplication (tensorCompletionFamily A V) (tensorCompletionFamily A U)
    (tensorCompletionTests (k₀ := k₀)) J (tensorCompletionContext A inside) ι fixed hinj

end SHIGURE.ConstrainedChanges
end
