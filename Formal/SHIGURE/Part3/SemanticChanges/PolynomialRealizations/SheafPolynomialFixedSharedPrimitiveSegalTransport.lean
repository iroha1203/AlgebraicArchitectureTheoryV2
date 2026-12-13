import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveSegal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextComparison

/-! # Splitting primitive paths over the prescribed shared models

## Implementation notes

Theorem 7.7. At each of the three actions use the general Segal square
with the very same functor as in the path comparison. Taking the inverse
square with its existing units and counits avoids a second choice of
how to reconstruct a path from a gluing.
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
variable {Y : Scheme.{u}} {U V : NamedContext D K} {S T : Over X}

/-- Theorem 7.7. Splitting commutes with scheme pullback. -/
def primitiveCoefficientSegal (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K) (n : ℕ) :=
  primitivePathSegalNaturality D (coefficientTotal D U f data) n

/-- Theorem 7.7 gluing comparison. Apply inverse Segal naturality to scheme pullback on the fixed
total category so the shared data travel with the path. -/
def primitiveCoefficientSegalInverse (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K) (n : ℕ) :=
  primitivePathSegalInverseNaturality D (coefficientTotal D U f data) n

/-- Theorem 7.7. Splitting commutes with supported context restriction. -/
def primitiveContextSegal (inside : U ≤ V) (data : SharedModels X K) (n : ℕ) :=
  primitivePathSegalNaturality D (restrictTotal D (data := data) inside) n

/-- Theorem 7.7. Gluing commutes with supported context restriction. -/
def primitiveContextSegalInverse (inside : U ≤ V) (data : SharedModels X K) (n : ℕ) :=
  primitivePathSegalInverseNaturality D (restrictTotal D (data := data) inside) n

/-- Theorem 7.7. Splitting commutes with pullback with the original datum refixed. -/
def rootedPrimitiveCoefficientSegal (U : NamedContext D K) (f : T ⟶ S) (data : SharedModels X K) (n : ℕ) :=
  primitivePathSegalNaturality D (rootedCoefficientTotal data D U f) n

/-- Theorem 7.7. Gluing commutes with pullback with the original datum refixed. -/
def rootedPrimitiveCoefficientSegalInverse (U : NamedContext D K) (f : T ⟶ S) (data : SharedModels X K) (n : ℕ) :=
  primitivePathSegalInverseNaturality D (rootedCoefficientTotal data D U f) n

end SHIGURE.PolynomialRealizations.FixedShared
