import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConstraints
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGaugeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReferenceTest

/-! # Fixed affine operations and the actual comparison test (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero

/-- All loops and their face are fixed. -/
def frozen : Layout (compareWith forward) where
  P := region
  candidates := ∅
  outside _ h := h.elim

/-- With identity comparison the repeated path has a lift. -/
def unchanged : signs.Source modTwo (compareWith forward) 0 where
  original := doubled.original
  law := by
    intro i x
    change reduce modTwo _ 0 + _ = _
    rw [map_zero,zero_add]
    rfl
  lift := doubled.lift

/-- Fixing every operation permits the prescribed family itself. -/
def originalLift : unchanged.Actual frozen ∅ :=
  ⟨unchanged.lift,fun _ _ => rfl,fun _ _ => zero_add _⟩

/-- The fixed law distinguishes zero and nonzero prescribed translations
even when both reduce to the same comparison. -/
theorem respects_test : unchanged.Respects frozen ∧ ¬ doubled.Respects frozen := by
  refine ⟨fun _ _ _ => zero_add _,fun h => ?_⟩
  exact invisible.2 (add_right_cancel ((h () trivial 0).trans (zero_add _).symm))

attribute [local instance] squareFree

/-- A nonzero displacement of the fixed loops changes the prescribed family. -/
theorem keeps_test : unchanged.Keeps frozen ∅ unchanged.lift ∧
    ¬ unchanged.Keeps frozen ∅ (unchanged.lifts (fun _ => (1 : ℤ) ⊗ₜ[ℤ] two)) := by
  refine ⟨fun _ _ => rfl,fun h => ?_⟩
  rw [unchanged.keeps_iff] at h
  exact nonzero (h ⟨(),(),false⟩ (.inl trivial))

/-- The identity is a comparison over the fully fixed part. -/
theorem original_arrow : Nonempty (unchanged.Arrow frozen ∅ originalLift originalLift) :=
  ⟨⟨fun _ => ⟨AffineEquiv.refl _ _,rfl,fun _ => rfl⟩,fun _ _ _ => rfl,fun _ _ => rfl⟩⟩

/-- The nonzero fixed comparison gives no lift of the repeated path. -/
theorem inconsistent : IsEmpty (doubled.Actual frozen ∅) := by
  refine ⟨fun g => ?_⟩
  have e := g.property.2 () 0
  exact invisible.2 (add_right_cancel (e.trans (zero_add _).symm))

end Test

end SHIGURE.AffineReduction
