import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextNerveLaws

/-! # The rooted polynomial comparison on every complete chain

## Implementation notes

The two conclusions are ContextUnitLaw and ContextTowerLaw on the change
nerve. Use the type of the generic proof to retain its functors without
expanding the chain categories. The maps are changeNerveMapIso applied to
rootedCoefficientContextIso, rootedCoefficientTotalUnit and
rootedCoefficientTotalTower, just as in the rooted nerve API.
-/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

/-- Theorem 7.7. At every level the nerve comparison for the supported
inclusion of Construction 7.5 preserves the actual rooted unit. -/
theorem rootedCoefficientContextNerve_unit (S : Over X) (n : ℕ) :
    type_of% (ContextUnitLaw.nerve (rootedCoefficientContext_unit data D inside S) n) :=
  ContextUnitLaw.nerve (rootedCoefficientContext_unit data D inside S) n

/-- Theorem 7.7. Applying the three supported comparisons of Construction 7.5
to chains preserves the rooted coefficient tower of Construction 7.4. -/
theorem rootedCoefficientContextNerve_tower {S T W : Over X} (f : T ⟶ S) (g : W ⟶ T) (n : ℕ) :
    type_of% (ContextTowerLaw.nerve (rootedCoefficientContext_tower data D inside f g) n) :=
  ContextTowerLaw.nerve (rootedCoefficientContext_tower data D inside f g) n

end SHIGURE.PolynomialRealizations.FixedShared
