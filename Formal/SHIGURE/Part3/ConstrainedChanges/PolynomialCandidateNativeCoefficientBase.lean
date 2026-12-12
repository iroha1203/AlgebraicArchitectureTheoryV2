import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeColumnPair
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeColumnUnit

/-! # Theory components of the coefficient unit and composition

## Implementation notes

Inclusion of the original model comparison lives over the
identity of the same theory.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y Z : Scheme.{u}}

/-- The unit in Theorem 8.6 keeps the original theory label. -/
theorem nativeUnit_base (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    ((nativePolynomialPullbackUnit X).hom.app A).base = 𝟙 A.base :=
  congrArg (fun c => Pseudofunctor.CoGrothendieck.Hom.base c) (nativePolynomialPullbackUnit_hom X A)

/-- The comparison of two changes of coefficients in Theorem 8.6
keeps the same theory even when the diagram has mixed arrows. -/
theorem nativePair_base (f : Y ⟶ X) (g : Z ⟶ Y) (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    ((nativePullbackPair f g).hom.app A).base = 𝟙 A.base :=
  congrArg (fun c => Pseudofunctor.CoGrothendieck.Hom.base c) (nativePullbackPair_hom f g A)

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
