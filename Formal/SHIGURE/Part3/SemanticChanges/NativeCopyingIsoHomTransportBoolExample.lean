import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportCoherence

/-! # A Bool comparison with the same endpoints can fail equality transport -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout.TransportExamples

open CategoryTheory

/-- Use a constant Boolean diagram to test whether equal endpoints alone force the carrier identity
required by Setting 7.1. -/
private abbrev boolDiagram : Discrete PUnit.{1} ⥤ Type := (Functor.const (Discrete PUnit.{1})).obj Bool

/-- Evaluate at the unique index to detect the effect of the Boolean comparison on the carrier in
the Setting 7.1 test. -/
private abbrev point : Discrete PUnit.{1} := Discrete.mk PUnit.unit

/-- Boolean negation gives an involutive comparison that fails the carrier identity test for Setting
7.1. -/
private def boolSwap : boolDiagram ≅ boolDiagram :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)) (by
      intro i j f
      funext x
      rfl)

/-- The identity on the actual Bool diagram has equality-transport components. -/
theorem boolIdentity_transport : isoHomTransport (Iso.refl boolDiagram) := fun _ => ⟨rfl, rfl⟩

/-- The Bool swap sends true to false and therefore fails the equality-transport hypothesis. -/
theorem boolSwap_notTransport : ¬ isoHomTransport boolSwap := by
  intro h
  obtain ⟨p, hp⟩ := h point
  have wrong : boolSwap.hom.app point = 𝟙 (boolDiagram.obj point) :=
    hp.trans (eqToHom_refl _ p)
  have value := congrArg (fun f : boolDiagram.obj point ⟶ boolDiagram.obj point => f true) wrong
  change false = true at value
  exact Bool.false_ne_true value

end SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout.TransportExamples
