import Formal.SHIGURE.Part6.RepairObservation.Effective.System
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve

/-! # An input consistent with the observed values

Proposition 21.9, third stage, and Theorem 21.25.

## Implementation notes

A selected observation is represented by a ring element at each
label, with any lifts for residues and arbitrary unused entries.
Consistency is checked independently of solvability of the correction
equation. This allows correct treatment of insoluble inputs.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith LocalVisibility.Affine
universe r j
variable {R : Type r} [CommRing R] {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n) (S : Finset J)
variable (y : J → R)

/-- Any lifted solution recovers an input producing the specified replies. -/
theorem input_matches (σ : Strategy R) {x} (hx : P.system O S *ᵥ x = P.values O S y) :
    P.input x ∈ P.F ∧ O.Matches S y (P.input x) :=
  ⟨P.point_mem _, (O.matches_slack_iff S σ _ _).mpr ⟨_, (P.system_iff O S y x).mp hx⟩⟩

/-- No attainable reply vector is lost in the auxiliary system. -/
theorem values_iff (σ : Strategy R) :
    (∃ x, P.system O S *ᵥ x = P.values O S y) ↔ ∃ v ∈ P.F, O.Matches S y v := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, P.input_matches O S y σ hx⟩
  · rintro ⟨v, hv, hm⟩
    obtain ⟨z, rfl⟩ := (P.mem_F_iff _).mp hv
    obtain ⟨w, hw⟩ := (O.matches_slack_iff S σ _ _).mp hm
    refine ⟨Fin.append z w, (P.system_iff _ _ _ _).mpr ?_⟩
    simpa only [input, headRows_append, tailRows_append] using hw

variable [IsDomain R] [DecidableEq R]

/-- Find a representative input for the replies or detect inconsistency. -/
def representative : Option (Fin n → R) :=
  ((σ.reduce (P.system O S)).solve (P.values O S y)).map P.input

/-- Only replies inconsistent with all inputs can fail the representative search. -/
theorem representative_none_iff :
    P.representative σ O S y = none ↔ ¬ ∃ v ∈ P.F, O.Matches S y v := by
  rw [representative, Option.map_eq_none_iff, Form.solve_none_iff, P.values_iff O S y σ]

/-- Every computed representative realizes all selected observations. -/
theorem representative_some {v} (h : P.representative σ O S y = some v) :
    v ∈ P.F ∧ O.Matches S y v := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact P.input_matches O S y σ ((σ.reduce _).solve_some _ hx)

/-- Actual replies always admit a computed representative. -/
theorem representative_exists {v} (hv : v ∈ P.F) (hm : O.Matches S y v) :
    ∃ w, P.representative σ O S y = some w := by
  cases h : P.representative σ O S y with
  | none => exact ((P.representative_none_iff σ O S y).mp h ⟨v, hv, hm⟩).elim
  | some w => exact ⟨w, rfl⟩

end SHIGURE.Correction.Effective.Data
