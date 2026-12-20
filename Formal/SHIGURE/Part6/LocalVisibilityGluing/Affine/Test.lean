import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.System
import Formal.SHIGURE.Part6.LocalVisibilityGluing.FieldElimination

/-! # Finding a false match in a nonempty local product

Proposition 20.26, the two failure branches of the parameter test.

## Implementation notes

We test the computed particular solution before inspecting a column.
If the particular solution fails, adding an arbitrary failing column
could cancel its defect. Only the branch with zero initial defect uses
a nonzero column to construct the counterexample.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [DecidableEq R]
variable {m n w q : ℕ} (a : Fin n → R) (T : Mat R n m)
variable (H : Mat R w n) (Q : Mat R q w) (s : Strategy R)

/-- When the first test passes and a column fails the second test,
adding the corresponding kernel generator produces a false public match. -/
theorem bad_column {t₀ : Fin m → R} (h : solvePublic a T H Q s = some t₀)
    (h₀ : H *ᵥ (a + T *ᵥ t₀) = 0) {j}
    (hj : (H * T * publicDirections T H Q s).col j ≠ 0) :
    let t := t₀ + (publicDirections T H Q s).col j
    Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 ∧ H *ᵥ (a + T *ᵥ t) ≠ 0 := by
  dsimp only
  rw [← Matrix.mulVec_single_one]
  constructor
  · exact (solvePublic_all a T H Q s h _).mpr ⟨_, rfl⟩
  · rw [difference_translate, h₀, zero_add, Matrix.mulVec_single_one]
    exact hj

/-- Proposition 20.26. Test all public matches or return an actual
parameter of a false match. Inconsistency of the public equation is
handled without any exact or public base hypothesis. -/
def checkParameters :
    (∀ t, Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 → H *ᵥ (a + T *ᵥ t) = 0) ⊕'
      {t // Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 ∧ H *ᵥ (a + T *ᵥ t) ≠ 0} :=
  match h : solvePublic a T H Q s with
  | none => .inl fun t ht => ((solvePublic_none_iff a T H Q s).mp h ⟨t, ht⟩).elim
  | some t₀ =>
    match scan (fun i => (H *ᵥ (a + T *ᵥ t₀)) i = 0) with
    | .inr k => .inr ⟨t₀, solvePublic_some a T H Q s h,
        fun he => k.property (congrFun he k.val)⟩
    | .inl h₀ =>
      match findNonzeroColumn (H * T * publicDirections T H Q s) with
      | .inl hG => .inl ((all_actual_iff a T H Q s h).mpr ⟨funext h₀, hG⟩)
      | .inr j => .inr ⟨t₀ + (publicDirections T H Q s).col j.val,
          bad_column a T H Q s h (funext h₀) j.property⟩

/-- The proof-carrying scan covers precisely the case where some matching
parameter fails actual agreement. -/
theorem checkParameters_failure_iff :
    (∃ x, checkParameters a T H Q s = .inr x) ↔
      ∃ t, Q *ᵥ (H *ᵥ (a + T *ᵥ t)) = 0 ∧ H *ᵥ (a + T *ᵥ t) ≠ 0 := by
  constructor
  · rintro ⟨x, _⟩
    exact ⟨x.val, x.property⟩
  · rintro ⟨t, ht, hn⟩
    cases checkParameters a T H Q s with
    | inl h => exact (hn (h t ht)).elim
    | inr x => exact ⟨x, rfl⟩

end SHIGURE.LocalVisibility.Affine
