import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathInterchangeSimplex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextComparison
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths

/-! # Reindexing the rooted coefficient and context comparison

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
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {S T : Over X} {U V : NamedContext D K}

/-- Theorem 7.7. Every ordinal operation preserves the interchange after
refixing both shared models over the original base. -/
theorem rootedPrimitivePathSquare_simplex (inside : U ≤ V) (f : T ⟶ S)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (pathInterchange_simplex
      (primitiveArrowEquiv D V (rootedData data S))
      (primitiveArrowEquiv D U (rootedData data S))
      (primitiveArrowEquiv D V (rootedData data T))
      (primitiveArrowEquiv D U (rootedData data T))
      (restrictTotal D (data := rootedData data S) inside) (rootedCoefficientTotal data D U f)
      (rootedCoefficientTotal data D V f) (restrictTotal D (data := rootedData data T) inside)
      (rootedContextComparison data D inside f) θ) :=
  pathInterchange_simplex
    (primitiveArrowEquiv D V (rootedData data S))
    (primitiveArrowEquiv D U (rootedData data S))
    (primitiveArrowEquiv D V (rootedData data T))
    (primitiveArrowEquiv D U (rootedData data T))
    (restrictTotal D (data := rootedData data S) inside) (rootedCoefficientTotal data D U f)
    (rootedCoefficientTotal data D V f) (restrictTotal D (data := rootedData data T) inside)
    (rootedContextComparison data D inside f) θ

end SHIGURE.PolynomialRealizations.FixedShared
