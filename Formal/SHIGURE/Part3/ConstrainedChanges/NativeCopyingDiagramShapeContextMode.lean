import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramShapeContext
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingBasedCompletionSelectorMode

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

section OriginalCopyingShape
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  {B : Type r} [Category.{hr} B] (anchor : CompletionCoefficientAnchor B)
  (tests : B ⥤ Scheme.{u}ᵒᵖ)
  (fixed : K ⥤ (tests.toPseudoFunctor.comp
    (totalCoefficientFamily (D.copyingContextFamily V))).obj (.mk anchor.base))

set_option cleanup.letToHave false in
/-- Use the same native copying comparison before imposing shape restriction. -/
def copyingBasedOriginalDiagramConditionalShapeContextCell :=
  nativeBasedOriginalDiagramConditionalShapeContextCell anchor
    (D.copyingContextFamily V) (D.copyingContextFamily U) tests J
    (copyingJointSchemeContext D tests inside) ι fixed hinj ι' L l square hinj'

end OriginalCopyingShape

section OriginalAllSchemesCopyingShape
variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  {U V : D.ClosedContextFamily} (inside : U ≤ V)
  (fixed : K ⥤ TotalCategory
    ((D.copyingContextFamily V).obj (.mk copyingAllSchemesCompletionAnchor.base)))

set_option cleanup.letToHave false in
/-- Shape restriction acts on the same original all-scheme Copying family. -/
def copyingAllSchemesOriginalDiagramConditionalShapeContextCell :=
  copyingBasedOriginalDiagramConditionalShapeContextCell ι hinj ι' L l square hinj'
    D inside copyingAllSchemesCompletionAnchor (𝟭 Scheme.{u}ᵒᵖ) fixed

end OriginalAllSchemesCopyingShape

end SHIGURE.ConstrainedChanges
end
