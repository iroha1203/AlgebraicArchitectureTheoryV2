import Formal.SHIGURE.Part3.ConstrainedChanges.NativeCompletionSelectorApplication
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange

/-! # Original copying completions on the original affine tests -/

universe u d hd x j hj k hk
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory AlgebraicGeometry SemanticChanges
open NativeDecoratedTransport NativeDecoratedTransport.PolynomialCoefficientPoints
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)

/-- Restrict the original Copying coefficient family to the affine test schemes. -/
private def copyingCompletionFamily (V : D.ClosedContextFamily) :=
  D.copyingContextFamily V

variable {U V : D.ClosedContextFamily}

/-- Read the native Copying context comparison on the same affine tests. -/
private def copyingCompletionContext (inside : U ≤ V) (R : Type u) [CommRing R] :
    FamilyComparison
      ((algebraSpecTests R).toPseudoFunctor.comp
        (totalCoefficientFamily (copyingCompletionFamily D V)))
      ((algebraSpecTests R).toPseudoFunctor.comp
        (totalCoefficientFamily (copyingCompletionFamily D U))) :=
  FamilyComparison.baseReindex (algebraSpecTests R) (copyingContextJointComparison D inside)

variable (inside : U ≤ V) (R : Type u) [CommRing R]
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ ((algebraSpecTests R).toPseudoFunctor.comp
    (totalCoefficientFamily (copyingCompletionFamily D V))).obj (.mk (CommAlgCat.of R R)))
  (hinj : Function.Injective ι.obj)

/-- Restrict the actual whole scheme comparison to the original affine
tests, preserving the same original primitive completion and selectors. -/
def copyingOriginalDiagramConditionalStrictTransport :
    NativeCompletionSelectorResult (copyingCompletionFamily D V) (copyingCompletionFamily D U)
      (algebraSpecTests R) J (copyingCompletionContext D inside R) ι fixed hinj :=
  nativeCompletionSelectorApplication (copyingCompletionFamily D V) (copyingCompletionFamily D U)
    (algebraSpecTests R) J (copyingCompletionContext D inside R) ι fixed hinj

end SHIGURE.ConstrainedChanges
end
