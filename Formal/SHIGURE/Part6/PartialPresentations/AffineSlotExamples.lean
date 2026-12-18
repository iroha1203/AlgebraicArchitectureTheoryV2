import Formal.SHIGURE.Part6.PartialPresentations.AffineSlots
import Formal.SHIGURE.Part6.PartialPresentations.AffineExample
import Formal.SHIGURE.Part6.PartialPresentations.RowExample
import Formal.SHIGURE.Part6.PartialPresentations.SlotSearch

/-! # An integer reading with and without dependence on a slot

## Implementation notes

Remove the observation of the double. The recorded quantity then ranges
over an entire integer line. The kernel test can recover a translate of
that quantity precisely when the slot is observed. A zero linear part
needs no observations, even with a nonzero offset.
-/

namespace SHIGURE.Observation.AffineExample
open Smith Matrix

/-- Keep the named quantity and the background equation. -/
def line : Presentation frame :=
  ⟨{w | w.quantity true .empty = 2 * w.quantity false .empty}, {entry false (.slot () rfl)}⟩

/-- The one observation reads the same name throughout the fiber. -/
theorem line_mem (w : World frame) :
    w ∈ line.Comp ↔ w.quantity true .empty = 2 * w.quantity false .empty ∧
      w.quantity false .empty = w.slot () := by
  rw [Presentation.mem_comp]
  simp only [line, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq, matches_iff]
  rfl

/-- Realize any integer in this presentation. -/
def atValue (x : ℤ) : ↥line.Comp := ⟨world x, (line_mem _).mpr ⟨rfl, rfl⟩⟩

/-- The system without rows from the deletion example realizes the full line. -/
def coordinates : Affine line (restrictRows (RowExample.system ℤ) some ∅) where
  coord w _ := w.quantity false .empty
  sound _ _ := RowExample.free ℤ _
  decode x _ := atValue (x 0)
  recover x _ := funext fun i => congrArg x (Subsingleton.elim 0 i)

/-- The record identifies the unique row with the slot. -/
def reading : coordinates.LinearSlots 1 where
  owner := fun _ => ()
  rows := 1
  compare := by
    intro i w z
    cases i
    rw [← ((line_mem _).mp w.property).2, ← ((line_mem _).mp z.property).2,
      one_mulVec, one_mulVec]
    exact ⟨fun h _ _ => h, fun h => h 0 rfl⟩

/-- Translate the measured quantity after applying the linear part. -/
def translated (B : Mat ℤ 1 1) := coordinates.output B (fun _ => 1)

/-- Decide the slot test over an infinite family by Smith reduction. -/
def decideReading (B : Mat ℤ 1 1) (J : Finset frame.Slot) :
    Decidable (Sufficient (translated B) (J : Set frame.Slot)) :=
  reading.decideSufficient J integerStrategy B (fun _ => 1) ⟨_, (atValue 0).property⟩

/-- The empty set suffices for the constant translate. -/
theorem constant_minimum :
    minimumSlots ⟨[()], by simp⟩ (translated 0) (decideReading 0) = some ∅ := by
  have hc (w z : ↥line.Comp) : translated 0 w = translated 0 z := by
    apply (coordinates.output_eq_iff _ _ _ _).mpr
    exact zero_mulVec _
  generalize he : (⟨[()], by simp⟩ : Enumeration frame.Slot) = e
  cases h : minimumSlots e (translated 0) (decideReading 0) with
  | none =>
    have hf := (minimumSlots_none_iff e _ (decideReading 0)).mp h
    exact ((empty_mem_differences_iff_not_sufficient_univ _).mp hf (fun a b _ => hc a b)).elim
  | some J =>
    have hm := (minimumSlots_some e _ (decideReading 0) h).1
    have hj := (minimal_sufficient_iff_eq_empty_of_constant _ _ hc).mp hm
    exact congrArg some (Finset.coe_injective (hj.trans Finset.coe_empty.symm))

/-- The same query with identity linear part cannot discard the slot. -/
theorem needs_observation : ¬ Sufficient (translated 1) ∅ := by
  intro h
  have he := (sufficient_iff _ _).mp h (atValue 1) (atValue 0) (fun _ hi => hi.elim)
  have hd := (coordinates.output_eq_iff 1 (fun _ => 1) _ _).mp he
  rw [one_mulVec, sub_eq_zero] at hd
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrFun hd 0)

/-- A representation by no rows would identify the readings at zero and one. -/
theorem no_zero_row_reading : ¬ Nonempty (coordinates.LinearSlots 0) := by
  rintro ⟨L⟩
  have h := (L.compare () (atValue 1) (atValue 0)).mpr (fun j => Fin.elim0 j)
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h

end SHIGURE.Observation.AffineExample
