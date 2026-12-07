import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramShapeContext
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

section OriginalPolynomialShape
open SHIGURE.PolynomialRealizations NativeDecoratedTransport.PolynomialCoefficientPoints

variable {I : Type d} [Category.{hd} I] (D : SetTheory.ChosenInterpretations.{u,d,hd,x} I)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Type u) [CommRing R]
  (fixed : K ⥤ (algebraFamily D V R).obj (.mk (CommAlgCat.of R R)))

set_option cleanup.letToHave false in
/-- Preserve the literal Spec test graph and the original polynomial context comparison. -/
def polynomialOriginalDiagramConditionalShapeContextCell :=
  nativeBasedOriginalDiagramConditionalShapeContextCell (algebraCompletionCoefficientAnchor R)
    (SheafContextFamilies.chosenCoefficientFamily D V)
    (SheafContextFamilies.chosenCoefficientFamily D U) (algebraSpecTests R) J
    (polynomialAlgebraContextComparison D inside R) ι fixed hinj ι' L l square hinj'

end OriginalPolynomialShape

end SHIGURE.ConstrainedChanges
end
