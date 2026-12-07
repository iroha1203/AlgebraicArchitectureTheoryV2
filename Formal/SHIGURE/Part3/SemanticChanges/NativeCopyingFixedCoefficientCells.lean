import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingAmbientTransportCells
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedTransportIsoLift

/-! # The actual scalar unit and composition on fixed Copying models -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R S T : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)

/-- The original native scalar unit in the actual fixed total category. -/
def fixedCoefficientUnit (A : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    fixedCoefficientBetween D names (𝟙 R) (fixedCoefficientData_id A) ≅ 𝟭 (FixedTotal D names A) :=
  FixedTotal.liftNativeNatIso D
    (fixedCoefficientBetween_forget D names (𝟙 R) (fixedCoefficientData_id A)) rfl
    (coefficientUnit D U R) (coefficientUnit_transport D U R)

/-- The original native scalar compositor compares the pasted change with
the direct one on the same prescribed fixed model structure. -/
def fixedCoefficientComposition (b : R ⟶ S) (c : S ⟶ T)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    (h : Copying.restrictStructure b.unop A = B)
    (k : Copying.restrictStructure c.unop B = C) :
    fixedCoefficientBetween D names b h ⋙ fixedCoefficientBetween D names c k ≅
      fixedCoefficientBetween D names (b ≫ c) (fixedCoefficientData_comp b c h k) :=
  let paste := FixedTotal.forgetComposite (fixedCoefficientBetween_forget D names b h)
    (fixedCoefficientBetween_forget D names c k)
  FixedTotal.liftNativeNatIso D paste
    (fixedCoefficientBetween_forget D names (b ≫ c) (fixedCoefficientData_comp b c h k))
    (coefficientComposition D U b c) (coefficientComposition_transport D U b c)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
