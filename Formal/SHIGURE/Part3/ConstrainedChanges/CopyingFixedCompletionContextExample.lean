import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionSelectorDisplay
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCompletionSupportedContext

/-! # The original fixed Copying completion in the smaller supported context -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite DeclarationContext

/-- Fix the opposite of the integral base scheme to vary only the declaration context in Theorem
8.12, step 5. -/
private abbrev sourceScheme := op CopyingPrimitiveExamples.base
/-- Select the unique theory index of the Boolean family for the fixed-theory restriction in Theorem
8.12, step 5. -/
private abbrev i : Discrete Unit := Discrete.mk ()
/-- Use the supported inclusion of the state context into the full context to restrict the fixed
diagram as in Construction 7.5. -/
private abbrev inside := CopyingSchemeCompletionFixture.restricted_le_retained
/-- Take the Boolean identity interpretation and its chosen comparisons as the family data for the
restriction in Construction 7.5. -/
private abbrev D := CopyingSchemeCompletionFixture.choices

/-- Apply the supported inclusion at the unique theory over the integral base to forget the relation
in Theorem 8.12, step 5. -/
private def contextMeaning : OriginalMeaning ⥤
    CopyingTheory.Models (Selected.theory (CopyingSchemeCompletionFixture.restricted.val i))
      CopyingPrimitiveExamples.base :=
  CoefficientTheoryFamily.coefficientChange
    (SetTheory.ChosenInterpretations.copyingContextFamilyAt D sourceScheme) (Quiver.Hom.op (homOfLE inside)) i

/-- The actual proper supported context restricts the same fixed Copying display. -/
def contextTransport : OriginalSelectorDisplay ≌ TargetSelectorDisplay contextMeaning :=
  copyingFixedGivenContextSelectorTransport D i inside sourceScheme (𝟭 WalkingParallelPair) fixedDiagram
    (𝟭 OriginalPackets) Function.injective_id originalEvaluation originalSelector

/-- The restricted strict display reads the same original packet and true witness. -/
theorem fixedCopyingContextSelectorAccepted :
    let x := contextTransport.functor.obj (sourceDisplay.inverse.obj acceptedPacket)
    x.fst.fst = originalPacket ∧ x.snd = Discrete.mk true :=
  selectedTarget_readout contextMeaning

/-- The supported context image reads the entire original Γ and its selector map. -/
theorem fixedCopyingContextSelectorGamma :
    let gamma := contextTransport.functor.map (sourceDisplay.inverse.map acceptedGamma)
    gamma.fst.fst = originalGamma ∧ gamma.snd = acceptedGamma.snd :=
  selectedTargetGamma_readout contextMeaning

/-- Invert the display equivalence for the supported restriction to test exclusion of the false
witness in (8.1). -/
private def contextDisplayReadout : TargetSelectorDisplay contextMeaning ⥤ SelectedPackets :=
  contextTransport.inverse ⋙ sourceDisplay.functor

/-- False remains excluded on this identical original admitted packet in the actual restricted display. -/
theorem fixedCopyingContextSelectorRejected :
    ¬ ∃ x : TargetSelectorDisplay contextMeaning,
      (contextDisplayReadout.obj x).fst = originalPacket ∧ x.snd = Discrete.mk false :=
  transportedFalseRejected contextMeaning

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
