import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathUnitSimplex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathContextAction

/-! # Reindexing the identity context restriction

## Implementation notes

Use the type of the general comparison at the original functors.
Expanding the fixed categories here would repeat the verification of
the lifted path maps already made in the general proof.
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
variable (U : NamedContext D K) (data : SharedModels X K)

/-- Theorem 7.7. Every ordinal operation respects the unit
comparison for supported restrictions on primitive paths. -/
theorem primitiveContextUnit_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (pathUnit_simplex (primitiveArrowEquiv D U data)
      (restrictTotal D (data := data) (le_refl U)) (eqToIso (restrictTotal_id D U data)) θ) :=
  pathUnit_simplex (primitiveArrowEquiv D U data)
    (restrictTotal D (data := data) (le_refl U)) (eqToIso (restrictTotal_id D U data)) θ

end SHIGURE.PolynomialRealizations.FixedShared
