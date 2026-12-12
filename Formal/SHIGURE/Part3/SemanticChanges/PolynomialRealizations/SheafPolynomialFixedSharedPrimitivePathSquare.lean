import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathInterchange

/-! # The whole primitive path comparison for a supported restriction

## Implementation notes

The four object bijections, the two original base changes and both
supported restrictions are supplied to one lift. Its pasting identity
uses those same data and the original coefficient square. The first
projection is the comparison and the second recovers its evaluation
on the nerve without expanding the four polynomial categories again.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {Y : Scheme.{u}} {U V : NamedContext D K}

variable (inside : U ≤ V) (f : Y ⟶ X) (data : SharedModels X K) (n : ℕ)

/-- Theorem 7.7. The two orders of transport are naturally isomorphic
on complete primitive paths, including all morphisms of paths. The
pasting equation identifies their evaluation with the fixed square. -/
def primitivePathSquare :=
  pathInterchange
    (primitiveArrowEquiv D V data) (primitiveArrowEquiv D U data)
    (primitiveArrowEquiv D V ((SharedModels.pullback f).obj data))
    (primitiveArrowEquiv D U ((SharedModels.pullback f).obj data))
    (restrictTotal D (data := data) inside) (coefficientTotal D U f data)
    (coefficientTotal D V f data)
    (restrictTotal D (data := (SharedModels.pullback f).obj data) inside)
    (eqToIso (coefficientTotal_context D inside f data)) n

end SHIGURE.PolynomialRealizations.FixedShared
