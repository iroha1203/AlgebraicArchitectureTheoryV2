import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeCoefficientUnitReadout

/-! # The actual scheme coefficient unit on whole polynomial diagrams -/

universe u d hd j hj c hc
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Use the locally free coefficient family of Proposition 7.9 to obtain the identity pullback cell
for Theorem 8.6. -/
private abbrev poly := LocallyFreePolynomialModels.schemeCoefficientFamily

/-- The scheme coefficient unit is the native total modification on all
locally free models and every original theory-changing arrow. -/
def nativePolynomialPullbackUnit (X : Scheme.{u}) :
    nativePolynomialPullback (𝟙 X) ≅ 𝟭 (TotalCategory (sheafPolynomialDiagramSemantics X)) :=
  Cat.Hom.toNatIso ((totalCoefficientFamily poly).mapId ⟨op X⟩)

/-- The forward whole unit reads exactly the original model identity cell
and remains at the original theory. -/
theorem nativePolynomialPullbackUnit_hom (X : Scheme.{u})
    (a : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    (nativePolynomialPullbackUnit X).hom.app a =
      (ι (sheafPolynomialDiagramSemantics X) a.base).map
        ((LocallyFreePolynomialModels.pullbackId (T := a.base.obj) X).hom.app a.fiber) := by
  let lift := ι (sheafPolynomialDiagramSemantics X) a.base
  let read (e : LocallyFreePolynomialModels.pullbackFunctor (T := a.base.obj) (𝟙 X) ≅ 𝟭 _) :=
    lift.map (e.hom.app a.fiber)
  have coefficient := LocallyFreePolynomialModels.schemeCoefficientFamily_coefficientUnit (op X) a.base
  exact (totalCoefficientUnit_hom poly (op X) a).trans (congrArg read coefficient)

end SHIGURE.ConstrainedChanges
