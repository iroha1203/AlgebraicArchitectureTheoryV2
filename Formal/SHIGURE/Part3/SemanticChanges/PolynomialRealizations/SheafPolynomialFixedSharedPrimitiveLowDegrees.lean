import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitivePaths
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveLowDegrees

/-! # The original model and change groupoids in degrees zero and one

## Implementation notes

Theorem 7.7. Evaluate the endpoint identifications of each path before
reading its vertices. Projecting the edge record alone would forget how
its two ends are identified with the actual vertices of the path.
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

/-- Theorem 7.7. A zero-length primitive path gives precisely an original model. -/
def primitivePathZero :
    RawArrowPaths.Paths (primitiveArrowEquiv D U data) 0 ≌ ModelGroupoid (FixedTotal D U data) :=
  (primitivePathEquivalence D U data 0).trans (changeNerveZeroEquivalence _)

/-- Theorem 7.7. Read the full change and all comparisons from a one-edge path. -/
def primitivePathOne :
    RawArrowPaths.Paths (primitiveArrowEquiv D U data) 1 ≌ ChangeGroupoid (FixedTotal D U data) :=
  (primitivePathEquivalence D U data 1).trans (changeNerveOneEquivalence _)

/-- Theorem 7.7. The zero-degree readout evaluates the unique vertex. -/
theorem primitivePathZero_vertex :
    (primitivePathZero D U data).functor =
      (primitivePathEquivalence D U data 0).functor ⋙ changeNerveVertex _ 0 0 := rfl

/-- Construction 7.4. The original source includes the source comparison. -/
theorem primitivePathOne_source :
    (primitivePathOne D U data).functor ⋙ source _ =
      (primitivePathEquivalence D U data 1).functor ⋙ changeNerveSource _ 1 := rfl

/-- Construction 7.4. The original target includes the target comparison. -/
theorem primitivePathOne_target :
    (primitivePathOne D U data).functor ⋙ target _ =
      (primitivePathEquivalence D U data 1).functor ⋙ changeNerveTarget _ 1 := rfl

end SHIGURE.PolynomialRealizations.FixedShared
