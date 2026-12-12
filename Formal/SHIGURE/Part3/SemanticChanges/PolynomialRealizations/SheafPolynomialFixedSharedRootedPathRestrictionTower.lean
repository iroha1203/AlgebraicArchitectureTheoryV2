import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathRestrictionTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextComparison
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedRestrictionCompNerve
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths

/-! # The composite supported restriction on complete primitive paths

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
variable {U V W : NamedContext D K} (i : U ≤ V) (j : V ≤ W)

/-- Theorem 7.7. The path comparison constructed from the rooted coefficient
action preserves composition of supported restrictions at every degree. -/
theorem rootedPrimitivePath_restrictComp (n : ℕ) :
    type_of% (NerveRestrictComp.paths (n := n)
      (F := rootedCoefficientTotal data D W f) (G := rootedCoefficientTotal data D V f)
      (L := rootedCoefficientTotal data D U f)
      (P := restrictTotal D (data := rootedData data S) j)
      (Q := restrictTotal D (data := rootedData data S) i)
      (R := restrictTotal D (data := rootedData data S) (i.trans j))
      (P' := restrictTotal D (data := rootedData data T) j)
      (Q' := restrictTotal D (data := rootedData data T) i)
      (R' := restrictTotal D (data := rootedData data T) (i.trans j))
      (x := rootedContextComparison data D j f) (y := rootedContextComparison data D i f)
      (z := rootedContextComparison data D (i.trans j) f)
      (primitiveArrowEquiv D W (rootedData data S))
      (primitiveArrowEquiv D V (rootedData data S))
      (primitiveArrowEquiv D U (rootedData data S))
      (primitiveArrowEquiv D W (rootedData data T))
      (primitiveArrowEquiv D V (rootedData data T))
      (primitiveArrowEquiv D U (rootedData data T))
      (rootedCoefficientContextNerve_restrictComp data D f i j n)) :=
  NerveRestrictComp.paths (n := n)
    (F := rootedCoefficientTotal data D W f) (G := rootedCoefficientTotal data D V f)
    (L := rootedCoefficientTotal data D U f)
    (P := restrictTotal D (data := rootedData data S) j)
    (Q := restrictTotal D (data := rootedData data S) i)
    (R := restrictTotal D (data := rootedData data S) (i.trans j))
    (P' := restrictTotal D (data := rootedData data T) j)
    (Q' := restrictTotal D (data := rootedData data T) i)
    (R' := restrictTotal D (data := rootedData data T) (i.trans j))
    (x := rootedContextComparison data D j f) (y := rootedContextComparison data D i f)
    (z := rootedContextComparison data D (i.trans j) f)
    (primitiveArrowEquiv D W (rootedData data S))
    (primitiveArrowEquiv D V (rootedData data S))
    (primitiveArrowEquiv D U (rootedData data S))
    (primitiveArrowEquiv D W (rootedData data T))
    (primitiveArrowEquiv D V (rootedData data T))
    (primitiveArrowEquiv D U (rootedData data T))
    (rootedCoefficientContextNerve_restrictComp data D f i j n)

end SHIGURE.PolynomialRealizations.FixedShared
