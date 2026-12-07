import Formal.SHIGURE.Part3.ConstrainedChanges.NativePrimitiveFixedDiagramExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionFixtureFamily

/-! # The actual fixed Copying selector before and after native changes -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open CopyingSchemeCompletionFixture PrimitiveDiagramCoefficientContextExamples

private abbrev base := CopyingPrimitiveExamples.base
private abbrev theory := CopyingBooleanRelationContext.oldTheory
private abbrev Meaning := CopyingTheory.Models theory base
private abbrev originalRaw (X Y : Meaning) :=
  CopyingTheory.PrimitiveModelMap (Interpretation.identity theory) X Y
private abbrev originalHom := copyingFixedNativeHomEquiv base theory

private def primitiveCollapse : originalRaw copyingModel copyingModel :=
  (originalHom copyingModel copyingModel).symm copyingCollapse

private def originalFlip : copyingModel ≅ copyingModel :=
  nativeCopied.mapIso CopyingBooleanRelationContext.nativeFlip

/-- Keep the whole original noninvertible copying edge at the fixed theory. -/
def fixedDiagram : WalkingParallelPair ⥤ Meaning :=
  nativeFixedParallelDiagram originalRaw originalHom primitiveCollapse

abbrev OriginalPackets := CopyingFixedNativeCompletion base theory (𝟭 WalkingParallelPair) fixedDiagram

/-- The two actual original endpoint marks include the genuine source swap. -/
def originalPacket : OriginalPackets :=
  nativeFixedParallelPacket originalRaw originalHom primitiveCollapse originalFlip (Iso.refl copyingModel)

def originalTarget : OriginalPackets :=
  nativeFixedParallelTarget originalRaw originalHom primitiveCollapse

/-- The complete original primitive comparison includes both endpoint equations. -/
def originalGamma : originalPacket ⟶ originalTarget :=
  (NativePrimitiveFixedCompletion.Comparison.homEquiv originalPacket originalTarget)
    (nativeFixedParallelComparison originalRaw originalHom primitiveCollapse originalFlip (Iso.refl copyingModel))

/-- All independently supplied packets and comparisons are admitted. The
observation is the original copied relation, read before either change. -/
def originalEvaluation : OriginalPackets ⥤ Discrete Bool :=
  (Functor.const OriginalPackets).obj (Discrete.mk relationValue)

abbrev originalSelector := 𝟭 (Discrete Bool)

abbrev SelectedPackets := CategoricalPullback originalEvaluation originalSelector

def acceptedPacket : SelectedPackets :=
  ⟨originalPacket, Discrete.mk true, eqToIso (congrArg Discrete.mk relationValue_true)⟩

def acceptedTarget : SelectedPackets :=
  ⟨originalTarget, Discrete.mk true, eqToIso (congrArg Discrete.mk relationValue_true)⟩

/-- The same original comparison has its selected true witness. -/
def acceptedGamma : acceptedPacket ⟶ acceptedTarget :=
  ⟨originalGamma, 𝟙 _, Subsingleton.elim _ _⟩

/-- The false selector cannot be supplied for the very same original packet. -/
theorem falseRejected :
    ¬ ∃ x : SelectedPackets, x.fst = originalPacket ∧ x.snd = Discrete.mk false := by
  rintro ⟨x, _, hw⟩
  have value : relationValue = x.snd.as := Discrete.eq_of_hom x.iso.hom
  exact Bool.noConfusion (relationValue_true.symm.trans (value.trans (congrArg Discrete.as hw)))

def originalReadout : OriginalPackets ⥤ DiagramCompletion (𝟭 WalkingParallelPair) fixedDiagram :=
  (nativePrimitiveFixedCompletionEquivalence originalRaw originalHom _ _).functor

end SHIGURE.ConstrainedChanges.CopyingFixedCompletionSelectorExample
end
