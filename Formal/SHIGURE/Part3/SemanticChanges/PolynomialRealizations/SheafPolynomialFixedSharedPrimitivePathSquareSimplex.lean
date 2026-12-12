import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathInterchangeSimplex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePathSquare

/-! # Ordinal operations on the actual polynomial interchange

The two pasted evaluations are those defining primitivePathSquare.
The displayed law is the equation between the two orders of reindexing
the comparison and transporting primitive paths.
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

/-- Theorem 7.7. Every face and degeneracy preserves the coefficient
and context comparison on all primitive polynomial paths. -/
theorem primitivePathSquare_simplex (inside : U ≤ V) (f : Y ⟶ X)
    (data : SharedModels X K) {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (pathInterchange_simplex
      (primitiveArrowEquiv D V data) (primitiveArrowEquiv D U data)
      (primitiveArrowEquiv D V ((SharedModels.pullback f).obj data))
      (primitiveArrowEquiv D U ((SharedModels.pullback f).obj data))
      (restrictTotal D (data := data) inside) (coefficientTotal D U f data)
      (coefficientTotal D V f data)
      (restrictTotal D (data := (SharedModels.pullback f).obj data) inside)
      (eqToIso (coefficientTotal_context D inside f data)) θ) :=
  pathInterchange_simplex
    (primitiveArrowEquiv D V data) (primitiveArrowEquiv D U data)
    (primitiveArrowEquiv D V ((SharedModels.pullback f).obj data))
    (primitiveArrowEquiv D U ((SharedModels.pullback f).obj data))
    (restrictTotal D (data := data) inside) (coefficientTotal D U f data)
    (coefficientTotal D V f data)
    (restrictTotal D (data := (SharedModels.pullback f).obj data) inside)
    (eqToIso (coefficientTotal_context D inside f data)) θ

end SHIGURE.PolynomialRealizations.FixedShared
