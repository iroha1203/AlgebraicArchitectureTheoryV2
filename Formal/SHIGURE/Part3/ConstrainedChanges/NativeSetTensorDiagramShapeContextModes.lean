import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramShapeContext
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange

/-! # Mixed shape and context cells over the original tests of all four meanings -/

universe u d hd x j hj k hk j' hj' k' hk' r hr
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (hinj : Function.Injective ι.obj)
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (square : l ⋙ ι ≅ ι' ⋙ L)
  (hinj' : Function.Injective ι'.obj)

section OriginalSetShape
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Type u) [CommRing R]
  (fixed : K ⥤ (totalCoefficientFamily
    (D.setContextCoefficientFamily (CommAlgCat.{u} R) V)).obj (.mk (CommAlgCat.of R R)))

set_option cleanup.letToHave false in
/-- Use the actual unchanged Set coefficient tests and the actual chosen context reduct. -/
def setOriginalDiagramConditionalShapeContextCell :=
  nativeBasedOriginalDiagramConditionalShapeContextCell (algebraCompletionCoefficientAnchor R)
    (D.setContextCoefficientFamily (CommAlgCat.{u} R) V)
    (D.setContextCoefficientFamily (CommAlgCat.{u} R) U) (𝟭 (CommAlgCat.{u} R)) J
    (FamilyComparison.baseReindex (𝟭 (CommAlgCat.{u} R))
      (setContextJointComparison D (CommAlgCat.{u} R) inside))
    ι fixed hinj ι' L l square hinj'

end OriginalSetShape

section OriginalTensorShape
variable {R : Type u} [CommRing R] {I : Type d} [Category.{hd} I]
  {D : TensorTheory.ChosenInterpretations R I} (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
  {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
  (fixed : K ⥤ (totalCoefficientFamily (TensorTheory.chosenFullCoefficientFamily A V)).obj
    (.mk (CommAlgCat.of R R)))

set_option cleanup.letToHave false in
/-- Use the original Tensor coefficient algebras and their actual context comparison. -/
def tensorOriginalDiagramConditionalShapeContextCell :=
  nativeBasedOriginalDiagramConditionalShapeContextCell (algebraCompletionCoefficientAnchor R)
    (TensorTheory.chosenFullCoefficientFamily A V)
    (TensorTheory.chosenFullCoefficientFamily A U) (𝟭 (CommAlgCat.{u} R)) J
    (FamilyComparison.baseReindex (𝟭 (CommAlgCat.{u} R)) (tensorContextJointComparison A inside))
    ι fixed hinj ι' L l square hinj'

end OriginalTensorShape

end SHIGURE.ConstrainedChanges
end
