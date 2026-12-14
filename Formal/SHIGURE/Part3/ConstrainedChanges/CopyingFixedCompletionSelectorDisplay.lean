import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionOriginalExample

/-! # The same fixed Copying packet and witness in a generated strict display -/

universe b hb
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open CategoryTheory CategoryTheory.Limits SemanticChanges

/-- The original native Copying meaning category of the chosen fixed model. -/
abbrev OriginalMeaning := CopyingTheory.Models
  CopyingBooleanRelationContext.oldTheory CopyingPrimitiveExamples.base

/-- Read the original primitive completion of every admitted packet. -/
abbrev admittedRecords := (𝟭 OriginalPackets) ⋙ originalReadout

/-- The strict evaluated display records the independently selected original witness. -/
abbrev SelectorDisplay {B : Type b} [Category.{hb} B] {fixed : WalkingParallelPair ⥤ B}
    (R : OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) fixed) :=
  CategoricalPullback
    (CategoricalPullback.π₁ R (IsStrictDiagramCompletion (𝟭 WalkingParallelPair) fixed).ι ⋙ originalEvaluation)
    originalSelector

/-- The selector records over the original strict fixed diagram display. -/
abbrev OriginalSelectorDisplay := SelectorDisplay admittedRecords

/-- Evaluate the original strict display at the same admitted packet and selector. -/
def sourceDisplay : OriginalSelectorDisplay ≌ SelectedPackets :=
  givenCompletionSelectorStrictification (𝟭 WalkingParallelPair) fixedDiagram admittedRecords
    Function.injective_id originalEvaluation originalSelector

variable {B : Type b} [Category.{hb} B] (r : OriginalMeaning ⥤ B)

/-- The target keeps the actual transported fixed diagram and original records. -/
abbrev transportedRecords :
    OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) (fixedDiagram ⋙ r) :=
  givenCompletionTransportedRecords (𝟭 WalkingParallelPair) fixedDiagram admittedRecords r

/-- The selector records over the transported strict fixed diagram display. -/
abbrev TargetSelectorDisplay := SelectorDisplay (transportedRecords r)

/-- Both displayed completions are constructed by the native meaning map on the original records. -/
def selectorTransport : OriginalSelectorDisplay ≌ TargetSelectorDisplay r :=
  givenCompletionSelectorTransport (𝟭 WalkingParallelPair) fixedDiagram admittedRecords
    Function.injective_id originalEvaluation originalSelector r

/-- Transport the actual strict restoration of the observed true witness. -/
def selectedTarget : TargetSelectorDisplay r :=
  (selectorTransport r).functor.obj (sourceDisplay.inverse.obj acceptedPacket)

/-- The native target retains the whole original packet and the admitted true witness. -/
theorem selectedTarget_readout :
    (selectedTarget r).fst.fst = originalPacket ∧ (selectedTarget r).snd = Discrete.mk true :=
  ⟨rfl, rfl⟩

/-- Transport the exact original Γ between the strict restorations of their original witnesses. -/
def selectedTargetGamma :=
  (selectorTransport r).functor.map (sourceDisplay.inverse.map acceptedGamma)

/-- The target's record and witness projections read the original Γ and selector arrow. -/
theorem selectedTargetGamma_readout :
    (selectedTargetGamma r).fst.fst = originalGamma ∧
      (selectedTargetGamma r).snd = acceptedGamma.snd :=
  ⟨rfl, rfl⟩

/-- For any meaning functor, invert the display equivalence to test the recovered selection against
the false witness in (8.1). -/
private def targetReadout : TargetSelectorDisplay r ⥤ SelectedPackets :=
  (selectorTransport r).inverse ⋙ sourceDisplay.functor

/-- A displayed point reading the original packet cannot carry the false witness. -/
theorem transportedFalseRejected :
    ¬ ∃ x : TargetSelectorDisplay r,
      ((targetReadout r).obj x).fst = originalPacket ∧ x.snd = Discrete.mk false := by
  rintro ⟨x, same, rejected⟩
  exact falseRejected ⟨(targetReadout r).obj x, same, rejected⟩

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
