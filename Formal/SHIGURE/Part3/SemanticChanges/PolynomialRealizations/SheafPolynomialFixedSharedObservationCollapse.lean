import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveChanges

/-! # Detecting the state collapse with the original shared value fixed -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges
open LocallyFreePolynomialModels NativeFixedReduct
open NativeCopyingTotalConsumers.ObservationFixture (chosen point)
open SheafPolynomialBasicExamples (base unitPoint unitPoint_ne_zero)

/-- Theorem 7.6. Cancelling the vertical unit recovers the original state map. -/
private theorem vertical_id {J : Type*} [Category* J] (F : Jᵒᵖ ⥤ Cat)
    (i : J) {A : F.obj (Opposite.op i)} (H : A ⟶ A)
    (same : verticalArrow F i H = 𝟙 _) : H = 𝟙 A := by
  let I := Pseudofunctor.CoGrothendieck.ι F.toPseudoFunctor' i
  have eq : I.map H = I.map (𝟙 A) := same.trans (I.map_id A).symm
  have state := ((Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp eq).2
  simp [I] at state
  exact (cancel_mono _).mp (state.trans (Category.id_comp _).symm)

/-- The state changes on the integral line although both original
observations commute and the designated value remains fixed. -/
theorem accepted_ne_id : accepted ≠ 𝟙 object := by
  intro same
  have original := vertical_id row point (carrierChange true) (congrArg Subtype.val same)
  have bad : (0 : line ⟶ line) = 𝟙 line :=
    congrArg (fun H : model ⟶ model => H.onSort ⟨false, Set.mem_univ _⟩) original
  let pullback := Scheme.Modules.pullback (𝟙 base)
  have witness := congrArg (fun f : line ⟶ line => unitPoint ≫ pullback.map f) bad.symm
  exact unitPoint_ne_zero (by
    simpa only [pullback.map_id, pullback.map_zero, Category.comp_id, comp_zero] using witness)

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
