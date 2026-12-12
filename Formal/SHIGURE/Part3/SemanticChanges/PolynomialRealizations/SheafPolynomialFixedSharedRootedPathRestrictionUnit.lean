import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathRestrictionUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextComparison
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedRestrictionNerve
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths

/-! # The identity supported restriction on complete primitive paths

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
variable {S T : Over X} (f : T ⟶ S)
variable (U : NamedContext D K)

/-- Theorem 7.7. The path comparison constructed from the rooted coefficient
action preserves the identity for supported restrictions at every degree. -/
theorem rootedPrimitivePath_restrictId (n : ℕ) :
    type_of% (NerveRestrictId.paths (n := n)
      (F := rootedCoefficientTotal data D U f)
      (P := restrictTotal D (data := rootedData data S) (le_refl U))
      (Q := restrictTotal D (data := rootedData data T) (le_refl U))
      (χ := rootedContextComparison data D (le_refl U) f)
      (primitiveArrowEquiv D U (rootedData data S))
      (primitiveArrowEquiv D U (rootedData data T))
      (rootedCoefficientContextNerve_restrictId data D f U n)) :=
  NerveRestrictId.paths (n := n)
    (F := rootedCoefficientTotal data D U f)
    (P := restrictTotal D (data := rootedData data S) (le_refl U))
    (Q := restrictTotal D (data := rootedData data T) (le_refl U))
    (χ := rootedContextComparison data D (le_refl U) f)
    (primitiveArrowEquiv D U (rootedData data S))
    (primitiveArrowEquiv D U (rootedData data T))
    (rootedCoefficientContextNerve_restrictId data D f U n)

end SHIGURE.PolynomialRealizations.FixedShared
