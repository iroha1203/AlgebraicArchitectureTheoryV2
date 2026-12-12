import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathTowerSimplex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextDiagram

/-! # Reindexing consecutive context restrictions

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
variable {U V W : NamedContext D K} (i : U ≤ V) (j : V ≤ W) (data : SharedModels X K)

/-- Theorem 7.7. The comparison of successive and direct restrictions
from W to U on the actual primitive paths respects all ordinal maps. -/
theorem primitiveContextTower_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (pathTower_simplex
      (primitiveArrowEquiv D W data) (primitiveArrowEquiv D V data) (primitiveArrowEquiv D U data)
      (restrictTotal D (data := data) j) (restrictTotal D (data := data) i)
      (restrictTotal D (data := data) (i.trans j)) (eqToIso (restrictTotal_comp D i j data)) θ) :=
  pathTower_simplex
    (primitiveArrowEquiv D W data) (primitiveArrowEquiv D V data) (primitiveArrowEquiv D U data)
    (restrictTotal D (data := data) j) (restrictTotal D (data := data) i)
    (restrictTotal D (data := data) (i.trans j)) (eqToIso (restrictTotal_comp D i j data)) θ

end SHIGURE.PolynomialRealizations.FixedShared
