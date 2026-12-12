import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths

/-! # The rooted coefficient unit after restriction on all primitive paths

## Implementation notes

The type of the generic path law keeps the actual rooted comparisons
and all their evaluation functors. Specialize it to the original edge
bijection at each corner before reducing any fixed category.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

/-- Theorem 7.7. The original restriction of Construction 7.5 preserves
the coefficient unit at every degree of the primitive path presentation. -/
theorem rootedPrimitivePath_unit (S : Over X) (n : ℕ) :
    type_of% (ContextUnitLaw.paths
      (primitiveArrowEquiv D V (rootedData data S)) (primitiveArrowEquiv D U (rootedData data S))
      (rootedCoefficientContext_unit data D inside S) n) :=
  ContextUnitLaw.paths
    (primitiveArrowEquiv D V (rootedData data S)) (primitiveArrowEquiv D U (rootedData data S))
    (rootedCoefficientContext_unit data D inside S) n

end SHIGURE.PolynomialRealizations.FixedShared
