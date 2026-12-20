import Formal.SHIGURE.Part6.RepairObservation.Effective.Directions

/-! # A failed generator or a proof of inclusion

Proposition 21.9 and Theorem 21.25, the two finite tests.

## Implementation notes

Both required conditions are membership in a submodule on all hidden
directions. A finite scan of the projected columns is complete because
their span is the entire hidden module. Only membership for a single
vector needs a decision. Failure returns a column in input coordinates.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith
universe r j
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n) (S : Finset J)
variable (W : Submodule R (Fin n → R))

/-- A submodule contains the hidden directions exactly when it
contains the computed generators. -/
theorem hidden_le_iff :
    (∀ u, P.Hidden O S u → u ∈ W) ↔ ∀ i, (P.generators σ O S).col i ∈ W := by
  constructor
  · exact fun h i => h _ (P.hidden_col σ O S i)
  · intro h u hu
    have hle : LinearMap.range (P.generators σ O S).mulVecLin ≤ W := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    exact hle ((P.hidden_iff_generated σ O S u).mp hu)

variable (test : ∀ u, Decidable (u ∈ W))

/-- Test the columns and retain a counterexample to the universal condition. -/
def failure : Option (Fin n → R) :=
  match @scan _ (fun i => (P.generators σ O S).col i ∈ W)
      (fun i => test ((P.generators σ O S).col i)) with
  | .inl _ => none
  | .inr i => some ((P.generators σ O S).col i.val)

/-- A successful scan is equivalent to the full condition. -/
theorem failure_none_iff :
    P.failure σ O S W test = none ↔ ∀ u, P.Hidden O S u → u ∈ W := by
  rw [P.hidden_le_iff σ O S W]
  unfold failure
  split
  · exact iff_of_true rfl (by assumption)
  · rename_i i _
    exact iff_of_false (by simp) (fun h => i.property (h i.val))

/-- A returned vector really is hidden and fails the required membership. -/
theorem failure_some {u} (h : P.failure σ O S W test = some u) :
    P.Hidden O S u ∧ u ∉ W := by
  unfold failure at h
  split at h
  · contradiction
  · rename_i i _
    exact Option.some.inj h ▸ And.intro (P.hidden_col σ O S i.val) i.property

end SHIGURE.Correction.Effective.Data
