import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgePartial
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclValue

/-! # The partial preservation test on the two labels of the declaration example -/

noncomputable section
namespace SHIGURE.SheafBridge.Example
open CategoryTheory AlgebraicGeometry SheafDecl.Example

/-- The test rejects either change separately, even with identity maps on carriers. -/
theorem pass_contrast {P : PrimitivePresentation.{0}} (B : Scheme.{0}) [Nonempty B]
    (p : P.signature.Partial) :
    Pass (marked B p Set.univ) (marked B p Set.univ) (𝟙 _) (𝟙 _) ∧
    ¬ Pass (marked B p Set.univ) (marked B p ∅) (𝟙 _) (𝟙 _) ∧
    ¬ Pass (marked B p Set.univ) (other B p) (𝟙 _) (𝟙 _) :=
  primitive_contrast B p

end SHIGURE.SheafBridge.Example
