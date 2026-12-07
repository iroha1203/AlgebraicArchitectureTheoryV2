import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionSelectorDisplay
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionInterchangeExample
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorShapePresentation

/-! # The actual fixed Copying interchange on both strict selector displays -/

universe b hb
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open CategoryTheory CategoryTheory.Limits

private def strictSelectorInterchange
    {B : Type b} [Category.{hb} B] {d : WalkingParallelPair ⥤ B}
    {R S : OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d} (chi : R ≅ S) :
    SelectorDisplay R ⥤ SelectorDisplay S :=
  givenCompletionSelectorRecordComparison (𝟭 WalkingParallelPair) d originalEvaluation originalSelector chi

/-- The native fixed χ acts on both actual strict selector displays, including their original gluing. -/
def fixedCopyingOriginalStrictSelectorChi :=
  strictSelectorInterchange fixedCopyingOriginalContextChi

private theorem strictSelectorInterchangeGamma
    {B : Type b} [Category.{hb} B] {d : WalkingParallelPair ⥤ B}
    {R S : OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d} (chi : R ≅ S) :
    let original := givenCompletionSelectorStrictification (𝟭 WalkingParallelPair) d R
      Function.injective_id originalEvaluation originalSelector
    let gamma := (strictSelectorInterchange chi).map (original.inverse.map acceptedGamma)
    gamma.fst.fst = originalGamma ∧ gamma.snd = acceptedGamma.snd :=
  ⟨rfl, rfl⟩

/-- The same original fixed primitive Γ and witness survive the actual mixed strict comparison. -/
theorem fixedCopyingOriginalStrictSelectorChi_gamma :
    type_of% (strictSelectorInterchangeGamma fixedCopyingOriginalContextChi) :=
  strictSelectorInterchangeGamma fixedCopyingOriginalContextChi

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
