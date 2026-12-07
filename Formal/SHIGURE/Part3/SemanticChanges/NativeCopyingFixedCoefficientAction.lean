import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeTransport

/-! # Native scalar change with its original prescribed Copying data -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R S T : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)

/-- Native coefficient restriction between two equally prescribed
coefficient structures uses the actual native map. -/
def fixedCoefficientBetween (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (same : Copying.restrictStructure b.unop A = B) :
    FixedTotal D names A ⥤ FixedTotal D names B := by
  cases same
  exact fixedCoefficientTotal D b names A

/-- The prescribed equality retains the entire original coefficient functor. -/
theorem fixedCoefficientBetween_forget (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (same : Copying.restrictStructure b.unop A = B) :
    fixedCoefficientBetween D names b same ⋙ FixedTotal.forget D names B =
      FixedTotal.forget D names A ⋙ coefficientTotal D U b := by
  cases same
  exact FixedTotal.liftFunctor_forget D (coefficientTotal D U b)
    (fun h => coefficientTotal_fixedReduct D b names h)
    (fun h => ⟨h.1, coefficientTotal_fixesShared D b names h.2⟩)

/-- The identity coefficient map retains the prescribed whole sheaf model. -/
theorem fixedCoefficientData_id (A : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    Copying.restrictStructure (𝟙 R : R ⟶ R).unop A = A :=
  congrArg (fun F : SheafStructure K (Scheme.zariskiTopology.over R.unop) ⥤
    SheafStructure K (Scheme.zariskiTopology.over R.unop) => F.obj A)
    (Copying.restrictStructureFunctor_id K R.unop)

/-- The direct coefficient composite retains the same prescribed native data. -/
theorem fixedCoefficientData_comp (b : R ⟶ S) (c : S ⟶ T)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    (h : Copying.restrictStructure b.unop A = B)
    (k : Copying.restrictStructure c.unop B = C) :
    Copying.restrictStructure (b ≫ c).unop A = C :=
  (Copying.restrictStructure_comp c.unop b.unop A).symm.trans
    ((congrArg (Copying.restrictStructure c.unop) h).trans k)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
