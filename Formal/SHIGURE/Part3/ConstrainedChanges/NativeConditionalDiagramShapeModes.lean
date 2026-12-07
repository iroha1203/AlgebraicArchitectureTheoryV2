import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramShapeIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingBasedCompletionSelectorMode
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedJointTransport

/-! # Actual semantic families for original evaluated shape restriction -/

universe u d hd x j hj k hk j' hj' k' hk' r hr
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J)
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (square : l ⋙ ι ≅ ι' ⋙ L)
  (hinj' : Function.Injective ι'.obj)

section OriginalSetShape
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Type u) [CommRing R]
  (fixed : K ⥤ (totalCoefficientFamily
    (D.setContextCoefficientFamily (CommAlgCat.{u} R) V)).obj (.mk (CommAlgCat.of R R)))

/-- Use the actual unchanged Set coefficient tests and the actual chosen context reduct. -/
def setOriginalDiagramConditionalStrictTransportOnShape :=
  nativeBasedOriginalDiagramConditionalStrictTransportOnShape (algebraCompletionCoefficientAnchor R)
    (D.setContextCoefficientFamily (CommAlgCat.{u} R) V)
    (D.setContextCoefficientFamily (CommAlgCat.{u} R) U) (𝟭 (CommAlgCat.{u} R)) J
    (FamilyComparison.baseReindex (𝟭 (CommAlgCat.{u} R))
      (setContextJointComparison D (CommAlgCat.{u} R) inside))
    ι fixed ι' L l square hinj'

end OriginalSetShape

section OriginalCopyingShape
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {B : Type r} [Category.{hr} B] (anchor : CompletionCoefficientAnchor B)
  (tests : B ⥤ Scheme.{u}ᵒᵖ)
  (fixed : K ⥤ (tests.toPseudoFunctor.comp
    (totalCoefficientFamily (D.copyingContextFamily V))).obj (.mk anchor.base))

/-- Use the same native copying comparison before imposing shape restriction. -/
def copyingBasedOriginalDiagramConditionalStrictTransportOnShape :=
  nativeBasedOriginalDiagramConditionalStrictTransportOnShape anchor
    (D.copyingContextFamily V) (D.copyingContextFamily U) tests J
    (copyingJointSchemeContext D tests inside) ι fixed ι' L l square hinj'

end OriginalCopyingShape

section OriginalAllSchemesCopyingShape
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (fixed : K ⥤ TotalCategory
    ((D.copyingContextFamily V).obj (.mk copyingAllSchemesCompletionAnchor.base)))

/-- Shape restriction acts on the same original all-scheme Copying family. -/
def copyingAllSchemesOriginalDiagramConditionalStrictTransportOnShape :=
  copyingBasedOriginalDiagramConditionalStrictTransportOnShape ι ι' L l square hinj'
    D inside copyingAllSchemesCompletionAnchor (𝟭 Scheme.{u}ᵒᵖ) fixed

end OriginalAllSchemesCopyingShape

section OriginalTensorShape
variable {R : Type u} [CommRing R] {I : Type d} [Category.{hd} I]
  {D : TensorTheory.ChosenInterpretations R I} (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
  {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
  (fixed : K ⥤ (totalCoefficientFamily (TensorTheory.chosenFullCoefficientFamily A V)).obj
    (.mk (CommAlgCat.of R R)))

/-- Use the original Tensor coefficient algebras and their actual context comparison. -/
def tensorOriginalDiagramConditionalStrictTransportOnShape :=
  nativeBasedOriginalDiagramConditionalStrictTransportOnShape (algebraCompletionCoefficientAnchor R)
    (TensorTheory.chosenFullCoefficientFamily A V)
    (TensorTheory.chosenFullCoefficientFamily A U) (𝟭 (CommAlgCat.{u} R)) J
    (FamilyComparison.baseReindex (𝟭 (CommAlgCat.{u} R)) (tensorContextJointComparison A inside))
    ι fixed ι' L l square hinj'

end OriginalTensorShape

section OriginalPolynomialShape
open SHIGURE.PolynomialRealizations NativeDecoratedTransport.PolynomialCoefficientPoints

variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Type u) [CommRing R]
  (fixed : K ⥤ (algebraFamily D V R).obj (.mk (CommAlgCat.of R R)))

/-- Preserve the literal Spec test graph and the original polynomial context comparison. -/
def polynomialOriginalDiagramConditionalStrictTransportOnShape :=
  nativeBasedOriginalDiagramConditionalStrictTransportOnShape (algebraCompletionCoefficientAnchor R)
    (SheafContextFamilies.chosenCoefficientFamily D V)
    (SheafContextFamilies.chosenCoefficientFamily D U) (algebraSpecTests R) J
    (polynomialAlgebraContextComparison D inside R) ι fixed ι' L l square hinj'

end OriginalPolynomialShape

end SHIGURE.ConstrainedChanges
end
