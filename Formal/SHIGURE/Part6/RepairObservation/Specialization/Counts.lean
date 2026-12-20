import Formal.SHIGURE.Part6.RepairObservation.Specialization.Query
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count

/-! # The two optimal adaptive costs in Example 21.14

## Implementation notes

Use the actual valid-output predicates and adaptive rule semantics of
§20.4. At a nonzero structural scalar the upper bound is an explicit
reconstruction from the unique named response. At zero, agreement on
every possible set of questions prevents any decision or correction.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization
open SHIGURE.Query SHIGURE.Query.Decision
variable {k F : Type*} [Field k] [Field F] (φ : Base k →+* F)

/-- Zero input is always repairable, including at the exceptional point. -/
theorem fits_zero : Fits φ 0 0 := (fits_iff φ 0 0).mpr (mul_zero _)

/-- At t = 0 the input one is impossible. -/
theorem one_impossible (ht : φ (parameter k) = 0) : ¬∃ h, Fits φ 1 h := by
  rintro ⟨h,hh⟩
  have e := (fits_iff φ 1 h).mp hh
  rw [ht, zero_mul] at e
  exact zero_ne_one e

/-- A common correction output cannot work for inputs zero and one,
whether or not the latter has a solution. -/
theorem incompatible (z : Option F) (h₀ : Corrects φ 0 z) (h₁ : Corrects φ 1 z) :
    False := by
  cases z with
  | none => exact h₀ ⟨0, fits_zero φ⟩
  | some h => exact zero_ne_one (((fits_iff φ 0 h).mp h₀).symm.trans ((fits_iff φ 1 h).mp h₁))

/-- The exceptional point makes the entire observation of zero and one
identical, hence incompatible outputs force infinite adaptive cost. -/
theorem impossible_count (ht : φ (parameter k) = 0) {Z : Type*} (P : F → Z → Prop)
    (h : ∀ z, P 0 z → P 1 z → False) : adaptiveCount (reply φ) P = ⊤ := by
  rw [adaptiveCount_eq_minCount (reply φ) P 0 (fun _ => False)]
  · exact minCount_eq_top_iff.mpr fun ⟨_,hf⟩ => hf
  · intro s z hz
    exact h z (hz 0 rfl) (hz 1 (observe_eq_iff.mpr fun j _ => by simp [reply_eq, ht]))
  · exact fun _ hf => hf.elim

/-- At zero, even the full named query cannot decide existence of a repair. -/
theorem decision_zero (ht : φ (parameter k) = 0) :
    adaptiveCount (reply φ) (Decides φ) = ⊤ :=
  impossible_count φ ht _ fun _ h₀ h₁ =>
    one_impossible φ ht (h₁.mp (h₀.mpr ⟨0,fits_zero φ⟩))

/-- At zero no adaptive numerical procedure can always return a valid output. -/
theorem numerical_zero (ht : φ (parameter k) = 0) :
    adaptiveCount (reply φ) (Corrects φ) = ⊤ :=
  impossible_count φ ht _ (incompatible φ)

/-- Recover the input from the one primitive evaluation at a nonzero point. -/
theorem recover (ht : φ (parameter k) ≠ 0) (v : F) :
    (φ (parameter k))⁻¹ * reply φ () v = v := by
  rw [reply_eq, inv_mul_cancel_left₀ ht]

/-- Away from zero, every input is solvable without asking any question. -/
theorem decision_nonzero (ht : φ (parameter k) ≠ 0) :
    adaptiveCount (reply φ) (Decides φ) = 0 := by
  apply adaptiveCount_zero _ true
  intro v
  exact ⟨fun _ => ⟨(φ (parameter k))⁻¹ * v, (fits_iff φ _ _).mpr
    (mul_inv_cancel_left₀ ht v)⟩, fun _ => rfl⟩

/-- One primitive query is necessary and sufficient for a numerical
correction at every nonzero point. -/
theorem numerical_nonzero (ht : φ (parameter k) ≠ 0) :
    adaptiveCount (reply φ) (Corrects φ) = 1 := by
  rw [adaptiveCount_eq_minCount (reply φ) (Corrects φ) 0 (fun s => () ∈ s)]
  · apply le_antisymm
    · simpa using (minCount_le (P := fun s => () ∈ s) (s := {()}) (by simp))
    · apply le_minCount
      intro s hs
      exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨(), hs⟩)
  · intro s z hz
    by_contra hs
    apply incompatible φ z (hz 0 rfl)
    apply hz 1
    apply observe_eq_iff.mpr
    rintro ⟨⟩ hj
    exact (hs hj).elim
  · intro s hs
    refine ⟨fun y => some ((φ (parameter k))⁻¹ *
      ((φ (parameter k))⁻¹ * y.val ⟨(),hs⟩)), fun v => ?_⟩
    change Fits φ v ((φ (parameter k))⁻¹ * ((φ (parameter k))⁻¹ * reply φ () v))
    rw [fits_iff, recover φ ht, mul_inv_cancel_left₀ ht]

end SHIGURE.Ariadne.Specialization
