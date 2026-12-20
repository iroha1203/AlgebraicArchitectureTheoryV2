import Formal.SHIGURE.Part4.Ariadne.FiberActualTest
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Target
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count

/-! # The cost of recovering two different targets in §21.9

## Implementation notes

The integer complex and the comparison are fixed as in the tests of
Theorem 11.21. For this zero differential a label cannot change the
value of a correction. The two target repairs have opposite lifting
outcomes. We ask for the whole endpoint, allowing failure only on the
empty fiber, and compute the optimum for any menu of observations.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target.Pair
open CategoryTheory Recovery Recovery.Test Query Query.Decision

local notation "π₀" => Recovery.compare (0 : complex ⟶ complex) (0 : ℤ)

/-- A single bit specifies which of the two actual target repairs is required. -/
def request : Bool → Object complex (0 : ℤ)
  | false => origin
  | true => unitTarget

/-- The same failure report is required at one and forbidden at zero. -/
theorem failure_pair :
    (Valid π₀ (request true) none ∧ ∀ a, ¬ Valid π₀ (request true) (some a)) ∧
      (∃ a, Valid π₀ (request false) (some a) ∧ ¬ Valid π₀ (request false) none) := by
  obtain ⟨x⟩ := fiber_zero_nonempty
  exact ⟨failure unitTarget fiber_one_empty, ⟨⟨origin,x⟩, success origin x⟩⟩

/-- No choice of source repair and reidentification can serve both requests. -/
theorem incompatible (z : Reply π₀) (h : Valid π₀ (request false) z) :
    ¬ Valid π₀ (request true) z := by
  cases z with
  | none =>
    obtain ⟨_, _, bad⟩ := failure_pair.2
    exact (bad h).elim
  | some a => exact failure_pair.1.2 a

/-- Sufficiency for the complete tagged reply is exactly separation of the targets. -/
theorem separates {Y : Type*} (q : Bool → Y) :
    Selects q (fun x => Valid π₀ (request x)) ↔ q false ≠ q true := by
  constructor
  · intro h eq
    obtain ⟨z,hz⟩ := (selects_iff_common _ _).mp h false
    exact incompatible z (hz false rfl) (hz true eq)
  · intro ne
    apply (Target.selects_iff q request π₀).mpr
    intro x y h _
    cases x <;> cases y
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl

variable {J : Type*} {A : J → Type*} (q : ∀ j, Bool → A j)

/-- A correct execution on the zero target must encounter a distinguishing
query. Conversely any set containing one recovers the full output. -/
theorem optimum :
    adaptiveCount q (fun x => Valid π₀ (request x)) =
      minCount (fun s : Finset J => ∃ j ∈ s, q j false ≠ q j true) := by
  apply adaptiveCount_eq_minCount _ _ false
  · intro s z hz
    by_contra h
    exact incompatible z (hz false rfl) (hz true <| observe_eq_iff.mpr fun j hj =>
      Classical.byContradiction fun ne => h ⟨j,hj,ne⟩)
  · rintro s ⟨j,hj,ne⟩
    exact (separates _).mpr fun eq => ne (observe_eq_iff.mp eq j hj)

/-- One query suffices, even for the full lift, whenever some query separates. -/
theorem cost_one (j : J) (ne : q j false ≠ q j true) :
    adaptiveCount q (fun x => Valid π₀ (request x)) = 1 := by
  rw [optimum]
  refine le_antisymm ?_ (le_minCount ?_)
  · have h := minCount_le (P := fun s : Finset J => ∃ i ∈ s, q i false ≠ q i true)
      (s := {j}) ⟨j, Finset.mem_singleton_self j, ne⟩
    simpa using h
  · rintro s ⟨i,hi,_⟩
    exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)

/-- If the menu cannot distinguish the targets, even an adaptive rule fails. -/
theorem cost_top (same : ∀ j, q j false = q j true) :
    adaptiveCount q (fun x => Valid π₀ (request x)) = ⊤ := by
  rw [optimum, minCount_eq_top_iff]
  rintro ⟨_, j, _, ne⟩
  exact ne (same j)

/-- Keeping the desired correction and forgetting it give different optimal costs. -/
theorem query_pair :
    adaptiveCount (fun (_ : Unit) (x : Bool) => (request x).value)
        (fun x => Valid π₀ (request x)) = 1 ∧
      adaptiveCount (fun (_ : Unit) (_ : Bool) => (0 : ℤ))
        (fun x => Valid π₀ (request x)) = ⊤ :=
  ⟨cost_one _ () (zero_ne_one : (0 : ℤ) ≠ 1), cost_top _ fun _ => rfl⟩

end SHIGURE.Ariadne.Conservation.Target.Pair
