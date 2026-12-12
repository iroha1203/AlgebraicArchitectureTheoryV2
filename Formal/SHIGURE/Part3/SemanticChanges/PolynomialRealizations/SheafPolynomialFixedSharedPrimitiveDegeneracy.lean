import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSimplicial

/-! # Reading the inserted identity on primitive polynomial paths

## Implementation notes

Retain the equality of the two vertex objects selected by the degeneracy.
Their positions in the reindexed chain differ, so a literal endomorphism
would require first replacing one of the two endpoints.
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

/-- Theorem 7.7. Duplicating a vertex inserts the primitive record of
the identity transported between the two occurrences of that vertex. -/
theorem primitiveDegeneracy_identity {n : ℕ}
    (path : RawArrowPaths.Paths (primitiveArrowEquiv D U data) n) (i : Fin (n + 1)) :
    let N := (primitivePathEquivalence D U data n).functor.obj path
    recover D U (changeNerveEdge ((changeNerveDegeneracy _ i).obj N) i.castSucc i.succ
      (Fin.castSucc_le_succ i)) =
      recover D U (eqToHom (changeNerveDegeneracy_duplicate _ i N)) := by
  intro N
  exact congrArg (recover D U) (changeNerveDegeneracy_inserted_identity _ i N)

end SHIGURE.PolynomialRealizations.FixedShared
