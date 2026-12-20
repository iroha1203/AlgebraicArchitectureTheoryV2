import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Modular

/-! # Integer lifts of an observation history

Theorem 21.25, comparison of actual and lifted answers.

## Implementation notes

The history may supply entries for every label. Its decoded vector
agrees with the selected equations exactly on the labels that were
asked. No feasibility or consistency assumption on the other entries
is needed. A second interface below uses only the selected components.
-/

namespace SHIGURE.Correction.Effective.Rows

open Matrix
universe j
variable {J : Type j} {n : ℕ} (O : Rows ℤ J n) (S : Finset J)

/-- Decode a response at every label to obtain the vector supplied
to the integral system of Theorem 21.25. -/
def decode (y : ∀ j, O.Answer j) (j : J) : ℤ := O.liftAnswer j (y j)

/-- Project a history down to the exact type of the selected observation. -/
def selected (y : ∀ j, O.Answer j) (j : S) : O.Answer j.val := y j.val

/-- A decoded history matches exactly when every selected answer matches. -/
theorem matches_decode_iff (y : ∀ j, O.Answer j) (v : Fin n → ℤ) :
    O.Matches S (O.decode y) v ↔ ∀ j ∈ S, O.ask j v = y j := by
  exact forall_congr' fun j => forall_congr' fun _ => (O.ask_eq_iff j v (y j)).symm

/-- The same decoded equations describe the actual selected additive map. -/
theorem matches_selected_iff_observe (y : ∀ j, O.Answer j) (v : Fin n → ℤ) :
    O.Matches S (O.decode y) v ↔ O.observe S v = O.selected S y := by
  rw [O.matches_decode_iff]
  exact ⟨fun h => funext fun j => h j.val j.property, fun h j hj => congrFun h ⟨j, hj⟩⟩

/-- Taking any subset of the actual replies supplies a consistent history. -/
theorem matches_reply (v : Fin n → ℤ) :
    O.Matches S (O.decode (fun j => O.ask j v)) v :=
  (O.matches_decode_iff S _ v).mpr (fun _ _ => rfl)

/-- On the full selection, consistency means that all labels agree,
even if no integer input was presupposed when the history was formed. -/
theorem matches_all_iff [Fintype J] (y : ∀ j, O.Answer j) (v : Fin n → ℤ) :
    O.Matches Finset.univ (O.decode y) v ↔ ∀ j, O.ask j v = y j := by
  simp only [matches_decode_iff, Finset.mem_univ, forall_const]

end SHIGURE.Correction.Effective.Rows
