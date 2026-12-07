import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedContextAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientCells
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingAmbientContextReadout
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingJointTotalComparisons

/-! # Actual fixed context and mixed transport cells in the Copying total category -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}

/-- The actual ambient context unit lifts to the original fixed model category. -/
def fixedContextUnit (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    FixedContextSupport.functor D (FixedContextSupport.id D names) data ≅ 𝟭 (FixedTotal D names data) :=
  FixedTotal.liftNativeNatIso D
    (FixedContextSupport.functor_forget D (FixedContextSupport.id D names) data) rfl
    (contextUnit D U R) (contextUnit_transport D U R)

/-- The actual ambient context compositor compares the two fixed transport paths. -/
def fixedContextComposition
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    (first : FixedContextSupport D middle large) (second : FixedContextSupport D small middle)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    FixedContextSupport.functor D first data ⋙ FixedContextSupport.functor D second data ≅
      FixedContextSupport.functor D (FixedContextSupport.comp D first second) data :=
  let paste := FixedTotal.forgetComposite (FixedContextSupport.functor_forget D first data)
    (FixedContextSupport.functor_forget D second data)
  FixedTotal.liftNativeNatIso D paste
    (FixedContextSupport.functor_forget D (FixedContextSupport.comp D first second) data)
    (contextComposition D first.inside second.inside R)
    (contextComposition_transport D first.inside second.inside R)

/-- The original native coefficient/context comparison acts on fixed models
with both routes ending at the same prescribed base-changed structure. -/
def fixedCoefficientContext
    {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large) (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (same : Copying.restrictStructure b.unop A = B) :
    FixedContextSupport.functor D context A ⋙ fixedCoefficientBetween D small b same ≅
      fixedCoefficientBetween D large b same ⋙ FixedContextSupport.functor D context B :=
  let left := FixedTotal.forgetComposite (FixedContextSupport.functor_forget D context A)
    (fixedCoefficientBetween_forget D small b same)
  let right := FixedTotal.forgetComposite (fixedCoefficientBetween_forget D large b same)
    (FixedContextSupport.functor_forget D context B)
  FixedTotal.liftNativeNatIso D left right (coefficientContextIso D context.inside b)
    (coefficientContext_app_eqToHom D context.inside b)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
