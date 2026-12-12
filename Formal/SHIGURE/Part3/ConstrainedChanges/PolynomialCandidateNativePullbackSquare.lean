import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # Pullbacks on the two sides of a test square

## Implementation notes

Use the compositor of the original coefficient family so naturality
includes arrows changing the polynomial theory.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {X Y Z W : Scheme.{u}}

/-- The two pullbacks in Theorem 8.6 use the actual total
coefficient compositor, including its action on translations. -/
def nativePullbackPair (f : Y ⟶ X) (g : Z ⟶ Y) :
    nativePolynomialPullback f ⋙ nativePolynomialPullback g ≅ nativePolynomialPullback (g ≫ f) :=
  (Cat.Hom.toNatIso ((totalCoefficientFamily LocallyFreePolynomialModels.schemeCoefficientFamily).mapComp
    f.op.toLoc g.op.toLoc)).symm

/-- Change the route through the coefficient square of Theorem 8.6
while keeping its common test scheme and its original model. -/
def nativePullbackSquare (f : Y ⟶ X) (g : Z ⟶ Y) (p : W ⟶ X) (q : Z ⟶ W)
    (h : g ≫ f = q ≫ p) :
    nativePolynomialPullback f ⋙ nativePolynomialPullback g ≅
      nativePolynomialPullback p ⋙ nativePolynomialPullback q :=
  nativePullbackPair f g ≪≫ eqToIso (congrArg nativePolynomialPullback h) ≪≫
    (nativePullbackPair p q).symm

end SHIGURE.ConstrainedChanges
