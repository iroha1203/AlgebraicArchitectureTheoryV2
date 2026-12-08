import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedContextCells
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedTransportEquality

/-! # The existing fixed scalar, declaration and mixed cells are equality transports -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory NativeCopyingTotalCellReadout

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W : D.ClosedContextFamily} {R S T : Scheme.{u}ᵒᵖ}

/-- The fixed scalar unit keeps the equality transport of the original scalar unit. -/
theorem fixedCoefficientUnit_transport (names : SharedNames D U K)
    (A : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    isoHomTransport (fixedCoefficientUnit D names A) :=
  FixedTotal.liftNativeNatIso_transport D
    (fixedCoefficientBetween_forget D names (𝟙 R) (fixedCoefficientData_id A)) rfl
    (coefficientUnit D U R) (coefficientUnit_transport D U R)

/-- The fixed scalar compositor keeps the equality transport of the original scalar compositor. -/
theorem fixedCoefficientComposition_transport (names : SharedNames D U K) (b : R ⟶ S) (c : S ⟶ T)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    (h : Copying.restrictStructure b.unop A = B) (k : Copying.restrictStructure c.unop B = C) :
    isoHomTransport (fixedCoefficientComposition D names b c h k) :=
  let paste := FixedTotal.forgetComposite (fixedCoefficientBetween_forget D names b h)
    (fixedCoefficientBetween_forget D names c k)
  FixedTotal.liftNativeNatIso_transport D paste
    (fixedCoefficientBetween_forget D names (b ≫ c) (fixedCoefficientData_comp b c h k))
    (coefficientComposition D U b c) (coefficientComposition_transport D U b c)

/-- The fixed context unit keeps the equality transport of the original context unit. -/
theorem fixedContextUnit_transport (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    isoHomTransport (fixedContextUnit D names data) :=
  FixedTotal.liftNativeNatIso_transport D
    (FixedContextSupport.functor_forget D (FixedContextSupport.id D names) data) rfl
    (contextUnit D U R) (contextUnit_transport D U R)

/-- The fixed context compositor keeps the equality transport of the original context compositor. -/
theorem fixedContextComposition_transport
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    (first : FixedContextSupport D middle large) (second : FixedContextSupport D small middle)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    isoHomTransport (fixedContextComposition D first second data) :=
  let paste := FixedTotal.forgetComposite (FixedContextSupport.functor_forget D first data)
    (FixedContextSupport.functor_forget D second data)
  FixedTotal.liftNativeNatIso_transport D paste
    (FixedContextSupport.functor_forget D (FixedContextSupport.comp D first second) data)
    (contextComposition D first.inside second.inside R)
    (contextComposition_transport D first.inside second.inside R)

/-- The fixed mixed cell keeps the equality transport of the original coefficient/context interchange. -/
theorem fixedCoefficientContext_transport {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large) (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (same : Copying.restrictStructure b.unop A = B) :
    isoHomTransport (fixedCoefficientContext D context b same) :=
  let left := FixedTotal.forgetComposite (FixedContextSupport.functor_forget D context A)
    (fixedCoefficientBetween_forget D small b same)
  let right := FixedTotal.forgetComposite (fixedCoefficientBetween_forget D large b same)
    (FixedContextSupport.functor_forget D context B)
  FixedTotal.liftNativeNatIso_transport D left right (coefficientContextIso D context.inside b)
    (coefficientContext_app_eqToHom D context.inside b)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
