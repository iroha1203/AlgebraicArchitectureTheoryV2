import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionSelectorDisplay
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCompletionSelectorModes

/-! # The original fixed Copying completion along nonflat reduction -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open CategoryTheory CategoryTheory.Limits SemanticChanges
open PrimitiveDiagramCoefficientContextExamples

/-- Keep the Boolean sort and nullary relation fixed while testing coefficient transport in Theorem
8.12, step 5. -/
private abbrev theory := CopyingBooleanRelationContext.oldTheory

/-- Use reduction modulo two to pull copied models back from the integral base for the fixed diagram
test of Theorem 8.12, step 5. -/
private def coefficientMeaning : OriginalMeaning ⥤ CopyingTheory.Models theory modTwoBase :=
  Copying.restrictCopyingCoefficients theory reduction

/-- The actual nonflat coefficient change rebuilds the same fixed Copying display. -/
def coefficientTransport : OriginalSelectorDisplay ≌ TargetSelectorDisplay coefficientMeaning :=
  copyingFixedGivenCoefficientSelectorTransport theory reduction (𝟭 WalkingParallelPair) fixedDiagram
    (𝟭 OriginalPackets) Function.injective_id originalEvaluation originalSelector

/-- The target reads the same whole original packet with the true witness. -/
theorem fixedCopyingCoefficientSelectorAccepted :
    let x := coefficientTransport.functor.obj (sourceDisplay.inverse.obj acceptedPacket)
    x.fst.fst = originalPacket ∧ x.snd = Discrete.mk true :=
  selectedTarget_readout coefficientMeaning

/-- The actual coefficient image reads the entire original Γ and its selector map. -/
theorem fixedCopyingCoefficientSelectorGamma :
    let gamma := coefficientTransport.functor.map (sourceDisplay.inverse.map acceptedGamma)
    gamma.fst.fst = originalGamma ∧ gamma.snd = acceptedGamma.snd :=
  selectedTargetGamma_readout coefficientMeaning

/-- Invert the display equivalence for reduction modulo two to test the original packet against the
false witness in (8.1). -/
private def coefficientDisplayReadout : TargetSelectorDisplay coefficientMeaning ⥤ SelectedPackets :=
  coefficientTransport.inverse ⋙ sourceDisplay.functor

/-- False remains excluded on this identical original admitted packet in the actual coefficient target. -/
theorem fixedCopyingCoefficientSelectorRejected :
    ¬ ∃ x : TargetSelectorDisplay coefficientMeaning,
      (coefficientDisplayReadout.obj x).fst = originalPacket ∧ x.snd = Discrete.mk false :=
  transportedFalseRejected coefficientMeaning

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
