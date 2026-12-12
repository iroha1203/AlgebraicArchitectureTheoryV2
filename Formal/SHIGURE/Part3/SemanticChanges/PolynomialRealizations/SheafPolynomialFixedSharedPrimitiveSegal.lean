import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePathTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # The Segal equivalence for primitive polynomial paths

## Implementation notes

Theorem 7.7. Split off the first edge only after evaluating both
endpoint identifications. A strict pullback would discard the supplied
isomorphism at the common vertex in (7.2). The inverse comparison uses
the units and counits of the very same equivalences.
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

/-- Theorem 7.7. Recover the actual first change, the remaining chain
and the specified isomorphism at their common vertex. -/
def primitivePathSegal (U : NamedContext D K) (data : SharedModels X K) (n : ℕ) :
    RawArrowPaths.Paths (primitiveArrowEquiv D U data) (n + 2) ≌
      ChangeNervePair (FixedTotal D U data) n :=
  evaluatedPathSegal n (primitivePathEquivalence D U data (n + 2))

variable {other : SharedModels Y K} (L : FixedTotal D U data ⥤ FixedTotal D V other)

/-- Theorem 7.7. Transport on actual primitive records respects splitting. -/
def primitivePathSegalNaturality (n : ℕ) :
    RawArrowPaths.map (primitiveArrowEquiv D U data) (primitiveArrowEquiv D V other) L (n + 2) ⋙
        (primitivePathSegal D V other n).functor ≅
      (primitivePathSegal D U data n).functor ⋙ changeNervePairMap L n :=
  evaluatedPathSegalNaturality n L (primitivePathEquivalence D U data (n + 2))
    (primitivePathEquivalence D V other (n + 2)) _ (primitivePathTransport D L (n + 2))

/-- Theorem 7.7. Transport on the same records respects reconstruction. -/
def primitivePathSegalInverseNaturality (n : ℕ) :
    (primitivePathSegal D U data n).inverse ⋙
        RawArrowPaths.map (primitiveArrowEquiv D U data) (primitiveArrowEquiv D V other) L (n + 2) ≅
      changeNervePairMap L n ⋙ (primitivePathSegal D V other n).inverse :=
  inverseEvaluationNaturality (primitivePathSegal D U data n) (primitivePathSegal D V other n)
    (primitivePathSegalNaturality D L n)

end SHIGURE.PolynomialRealizations.FixedShared
