import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveComparison
import Formal.SHIGURE.Part3.SemanticChanges.NativeRawArrowPathTransport

/-! # Indexed primitive polynomial changes and their composable paths

## Implementation notes

Construction 7.5 supplies the independent primitive maps. The record category
uses the existing raw-arrow construction. Its comparison equivalence below
identifies every morphism with the two original theory and state comparisons,
their two squares and both fixed-value conditions. No further object or
path witness is imposed on a single change.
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
variable (U : NamedContext D K)

/-- Theorem 7.6. Retain the primitive data when passing from the core to
the underlying arrow, so the same record can be used at every nerve edge. -/
def primitiveArrowEquiv (data : SharedModels X K) :
    (Σ A B : FixedTotal D U data, PrimitiveFixedChange D U A B) ≃ Arrow (FixedTotal D U data) :=
  (primitiveChangeEquiv D U data).trans
    ⟨Core.of, Core.mk, fun _ => rfl, fun _ => rfl⟩

/-- Theorem 7.6. All primitive changes, with their invertible comparisons. -/
abbrev PrimitiveChanges (data : SharedModels X K) :=
  RawArrowPaths.Records (primitiveArrowEquiv D U data)

/-- Theorem 7.6. Evaluating the independent objects and their comparisons
gives the full change groupoid of the original fixed polynomial category. -/
def primitiveEquivalence (data : SharedModels X K) :
    PrimitiveChanges D U data ≌ ChangeGroupoid (FixedTotal D U data) :=
  RawArrowPaths.changeEquivalence (primitiveArrowEquiv D U data)

/-- Theorem 7.7. In every degree the primitive records and both endpoint
identifications of each edge give the original whole polynomial nerve. -/
def primitivePathEquivalence (data : SharedModels X K) (n : ℕ) :
    RawArrowPaths.Paths (primitiveArrowEquiv D U data) n ≌
      ChangeNerveGroupoid (FixedTotal D U data) n :=
  RawArrowPaths.pathEquivalence (primitiveArrowEquiv D U data) n

end SHIGURE.PolynomialRealizations.FixedShared
