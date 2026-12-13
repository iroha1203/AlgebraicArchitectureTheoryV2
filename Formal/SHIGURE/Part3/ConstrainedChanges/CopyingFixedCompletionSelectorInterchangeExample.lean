import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionSelectorDisplay
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingFixedCompletionInterchangeExample
import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorShapePresentation

/-! # The actual fixed Copying interchange on both strict selector displays -/

universe b hb
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open CategoryTheory CategoryTheory.Limits

/-- Lift a natural isomorphism of readouts over the same fixed pair to the strict displays with the
Boolean selector after Theorem 8.12. -/
private def strictSelectorInterchange
    {B : Type b} [Category.{hb} B] {d : WalkingParallelPair ⥤ B}
    {R S : OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d} (chi : R ≅ S) :
    SelectorDisplay R ⥤ SelectorDisplay S :=
  givenCompletionSelectorRecordComparison (𝟭 WalkingParallelPair) d originalEvaluation originalSelector chi

/-- The native fixed χ acts on both actual strict selector displays, including their original gluing. -/
def fixedCopyingOriginalStrictSelectorChi :=
  strictSelectorInterchange fixedCopyingOriginalContextChi

/-- Check that a readout isomorphism over the fixed pair preserves both the restored comparison of
(8.2) and its true selector arrow. -/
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

/-- Use injectivity of the identity shape inclusion to compare the two strict restorations along a
readout isomorphism in Theorem 8.12, step 5. -/
private abbrev strictSelectorRestoration
    {B : Type b} [Category.{hb} B] {d : WalkingParallelPair ⥤ B}
    {R S : OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d} (chi : R ≅ S) :=
  givenCompletionSelectorRecordComparison_restoration (𝟭 WalkingParallelPair) d
    originalEvaluation originalSelector chi Function.injective_id

/-- The actual mixed fixed χ commutes with restoration into both strict selectors. -/
def fixedCopyingOriginalStrictSelectorRestoration :=
  strictSelectorRestoration fixedCopyingOriginalContextChi

/-- Apply naturality of the restoration isomorphism to the accepted Boolean comparison to check the
two routes in Theorem 8.12, step 5. -/
private theorem strictSelectorRestorationNaturality
    {B : Type b} [Category.{hb} B] {d : WalkingParallelPair ⥤ B}
    {R S : OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) d} (chi : R ≅ S) :
    let source := givenCompletionSelectorStrictification (𝟭 WalkingParallelPair) d R
      Function.injective_id originalEvaluation originalSelector
    let target := givenCompletionSelectorStrictification (𝟭 WalkingParallelPair) d S
      Function.injective_id originalEvaluation originalSelector
    let restore := (strictSelectorRestoration chi).hom
    (strictSelectorInterchange chi).map (source.inverse.map acceptedGamma) ≫
        restore.app acceptedTarget =
      restore.app acceptedPacket ≫ target.inverse.map acceptedGamma :=
  (strictSelectorRestoration chi).hom.naturality acceptedGamma

/-- The two restoration routes agree on the entire accepted comparison,
including the strict completion and selector gluing. -/
theorem fixedCopyingOriginalStrictSelectorRestoration_gamma :
    type_of% (strictSelectorRestorationNaturality fixedCopyingOriginalContextChi) :=
  strictSelectorRestorationNaturality fixedCopyingOriginalContextChi

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
