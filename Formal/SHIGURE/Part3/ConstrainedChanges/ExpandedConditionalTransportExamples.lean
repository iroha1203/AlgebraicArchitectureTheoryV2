import Formal.SHIGURE.Part3.ConstrainedChanges.ExpandedConditionalTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples

/-! # Distinct codomains under componentwise strict transport -/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

namespace Examples

/-- Select one of the two displays as an object of the induced category. -/
def displayName (b : Bool) : IdentifiedRuleNames := b

/-- The unique arrow between the two distinct displays in the indiscrete two-object groupoid. -/
private def displayIso : displayName false ≅ displayName true :=
  InducedCategory.isoMk (F := fun _ : Bool => Discrete.mk PUnit.unit)
    (X := displayName false) (Y := displayName true) (Iso.refl _)

/-- The only original record displays the identity of the first object. -/
def displayRecord : Discrete PUnit.{1} ⥤ ChangeGroupoid IdentifiedRuleNames :=
  (Functor.const _).obj (change IdentifiedRuleNames (𝟙 (displayName false)))

/-- The same record can be displayed as a change with a distinct codomain. -/
def strictDisplay :
    StrictEndpointFiber (CategoricalPullback.π₂ displayRecord (𝟭 _) ⋙
      EndpointChoice.source.functor IdentifiedRuleNames) ⟨displayName false⟩ :=
  let c : IsoExpanded displayRecord :=
    ⟨⟨PUnit.unit⟩, change IdentifiedRuleNames displayIso.hom,
      Core.isoMk (Arrow.isoMk (Iso.refl _) displayIso (by simp [displayRecord, change]))⟩
  ⟨endpointFiberObj _ _ c (Iso.refl _), ⟨rfl, rfl⟩⟩

/-- Identity transport of the displayed change keeps its second object. Collapse and restoration
choose the first object as codomain. The unit compares these distinct displays in the strict fiber. -/
theorem componentwise_display_codomain_differs :
    let x := strictDisplay
    let H := strictEndpointPresentation displayRecord .source ⟨displayName false⟩
    let restored := H.inverse.obj (H.functor.obj x)
    ((mapChanges (𝟭 IdentifiedRuleNames)).obj x.obj.fst.snd).of.right ≠
      restored.obj.fst.snd.of.right ∧ Nonempty (x ≅ restored) :=
  ⟨(fun h => Bool.false_ne_true h.symm),
    ⟨(strictEndpointPresentation displayRecord .source ⟨displayName false⟩).unitIso.app _⟩⟩

end Examples

end SHIGURE.ConstrainedChanges
