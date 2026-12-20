import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Representative
import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Counterexamples
import Formal.SHIGURE.Part6.RepairObservation.Effective.Integer

/-! # Mixed integer answers in the parity example

Example 21.26(1), the calculated kernel conditions of Theorem 21.25.

## Implementation notes

Use the two generator presentation of the integer line. Both questions
evaluate the same row. The first returns a residue modulo two and the
second the entire signed integer. This tests the actual decoding step
and the distinction between decision and numerical witnesses.
-/

namespace SHIGURE.Correction.Effective.Integer

open Matrix Smith

/-- At zero modulus, decoding an exact negative input preserves its sign. -/
theorem negative_value : rows.liftAnswer true (rows.ask true (fun _ => -3)) = -3 := by
  rw [rows.lift_exact true rfl, observed]

/-- Parity identifies zero and two. The exact integer reading separates them. -/
theorem shared_parity :
    rows.observe {false} 0 = rows.observe {false} (fun _ => 2) ∧
      rows.observe {true} 0 ≠ rows.observe {true} (fun _ => 2) := by
  rw [map_zero, map_zero, eq_comm, ne_comm, rows.observe_zero_iff]
  exact ⟨hidden_pair.1.2, fun h => hidden_pair.2 ⟨direction _, (rows.observe_zero_iff _ _).mp h⟩⟩

/-- With parity alone the computed tag is correct on every unknown integer. -/
theorem parity_output (v : Fin 1 → ℤ) :
    data.E.Decision v
      (data.output integerStrategy rows {false}
        (rows.liftReplies {false} (rows.observe {false} v))).isSome :=
  data.output_decision_observe _ _ _ parity_decision (direction _) rfl

/-- With both rows the computed vector or failure symbol is correct. -/
theorem exact_output (v : Fin 1 → ℤ) :
    data.E.Valid v
      (data.output integerStrategy rows Finset.univ
        (rows.liftReplies Finset.univ (rows.observe Finset.univ v))) :=
  data.output_numerical_observe _ _ _ exact_numerical (direction _) rfl

/-- The computed numerical pair has the same actual ZMod response. -/
theorem parity_pair :
    ∃ v u, data.numericalWitness integerStrategy rows {false} = some (v, u) ∧
      rows.ask false v = rows.ask false (v + u) ∧
      ¬ ∃ z, data.E.Valid v z ∧ data.E.Valid (v + u) z := by
  obtain ⟨v₀, _, _, hs, _⟩ := no_question_pair
  obtain ⟨v, u, hw⟩ := data.numericalWitness_exists rows {false}
    ⟨v₀, direction _, hs⟩ (fun h => parity_numerical ((data.numericalFailure_iff_observe _ _).mpr h))
  obtain ⟨_, _, he, _, hn⟩ := data.numericalWitness_observe _ _ hw
  exact ⟨_, _, hw, (rows.observe_eq_iff _ _ _).mp he false
    (Finset.mem_singleton_self _), hn⟩

end SHIGURE.Correction.Effective.Integer
