import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientFixedContext

/-! # Evaluating transport of whole primitive paths

## Implementation notes

Use the same primitive arrow equivalence at each corner. The paths retain
their two gluing isomorphisms on every edge. The comparison before and
after evaluation is a natural isomorphism on the whole path groupoid.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} {data : SharedModels X K}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {Y : Scheme.{u}} {U V : NamedContext D K}

/-- Theorem 7.7. Transport the original polynomial records and both gluing
isomorphisms, then evaluate in the target nerve. -/
def primitivePathTransport {other : SharedModels Y K}
    (L : FixedTotal D U data ⥤ FixedTotal D V other) (n : ℕ) :
    RawArrowPaths.map (primitiveArrowEquiv D U data) (primitiveArrowEquiv D V other) L n ⋙
        (primitivePathEquivalence D V other n).functor ≅
      (primitivePathEquivalence D U data n).functor ⋙ changeNerveMap L n :=
  RawArrowPaths.map_evaluation (primitiveArrowEquiv D U data) (primitiveArrowEquiv D V other) L n

/-- Theorem 7.7. The actual base change of Setting 7.1 acts on primitive paths. -/
def primitiveCoefficientEvaluation (U : NamedContext D K) (f : Y ⟶ X)
    (data : SharedModels X K) (n : ℕ) :=
  primitivePathTransport D (coefficientTotal D U f data) n

/-- Theorem 7.7. The supported restriction of Construction 7.5 acts on primitive paths. -/
def primitiveRestrictionEvaluation (inside : U ≤ V) (data : SharedModels X K) (n : ℕ) :=
  primitivePathTransport D (restrictTotal D (data := data) inside) n

end SHIGURE.PolynomialRealizations.FixedShared
