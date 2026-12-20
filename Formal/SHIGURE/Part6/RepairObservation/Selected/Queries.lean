import Formal.SHIGURE.Part6.RepairObservation.Selected.Law
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Queries that force the selector and a particular bit

## Implementation notes

For each index, consider the table that is zero just at that position
and one everywhere else. On the input selecting that position, changing
just the selected bit or changing just the selector reverses the law.
Thus every sufficient set, and even the set of questions in one correct
run at that input, contains both particular questions. This gives a
common argument for the count and weighted bounds.
-/

namespace SHIGURE.Query.Selected

open Decision

/-- Proposition 21.16. The selector query is `none` and the individual
bit queries are `some i`. -/
abbrev Question (m : ℕ) := Option (Fin m)

variable {m : ℕ}

/-- The exact typed replies distinguish an index from a field element. -/
def Reply : Question m → Type
  | none => Fin m
  | some _ => Bit

/-- Proposition 21.16. Each query evaluates the appropriate primitive operation. -/
def read : ∀ j : Question m, Input m → Reply j
  | none, x => selector x
  | some i, x => lookup x (named x i)

/-- The first possible primitive query reads the actual index. -/
theorem read_index (x : Input m) : read none x = x.1 := rfl

/-- Every other primitive query reads the indicated entry of the bit table. -/
theorem read_bit (i : Fin m) (x : Input m) : read (some i) x = x.2 i := rfl

/-- Proposition 21.16. An affirmative answer asserts existence of a repair. -/
def valid (x : Input m) (z : Bool) : Prop :=
  z = true ↔ Nonempty (Repairs x)

/-- The law and solution semantics give the required decision problem. -/
theorem valid_iff (x : Input m) (z : Bool) : valid x z ↔ (z = true ↔ x.2 x.1 = 0) := by
  rw [valid, repairs_iff]

/-- The Boolean evaluation to perform on a bit reply. -/
def zeroTest (b : Bit) : Bool := decide (b = 0)

/-- The decision of the actual selected bit answers the repair question. -/
theorem valid_decide (x : Input m) : valid x (decide (x.2 x.1 = 0)) :=
  (valid_iff _ _).mpr (by rw [decide_eq_true_eq])

/-- A table with only the selected bit zero. -/
def base (i : Fin m) : Input m :=
  (i, fun j => if j = i then 0 else 1)

/-- Changing only the zero bit in the given table makes the law fail. -/
def changedBit (i : Fin m) : Input m := (i, fun _ => 1)

/-- Select a different position in the very same table. -/
def changedIndex (i j : Fin m) : Input m := (j, (base i).2)

/-- For at least two named indices there is a distinct comparison position. -/
theorem exists_other (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  let a : Fin m := ⟨0, Nat.lt_of_succ_lt hm⟩
  let b : Fin m := ⟨1, hm⟩
  by_cases eq : a = i
  · refine ⟨b, ?_⟩
    intro h
    exact Nat.one_ne_zero (congrArg Fin.val (h.trans eq.symm))
  · exact ⟨a, eq⟩

/-- Proposition 21.16. One input forces the selector and its specified
bit in every observation admitting a shared answer at that input. -/
theorem forced_pair (hm : 2 ≤ m) (i : Fin m) {s : Set (Question m)} {z : Bool}
    (same : ∀ y, observe read s (base i) = observe read s y → valid y z) :
    none ∈ s ∧ some i ∈ s := by
  have yes : z = true :=
    ((valid_iff _ _).mp (same (base i) rfl)).mpr (by simp [base])
  constructor
  · by_contra miss
    obtain ⟨j, ne⟩ := exists_other hm i
    have eq : observe read s (base i) = observe read s (changedIndex i j) := by
      apply observe_eq_iff.mpr
      intro k hk
      cases k with
      | none => exact (miss hk).elim
      | some k => rfl
    have h := ((valid_iff _ _).mp (same _ eq)).mp yes
    exact (one_ne_zero : (1 : Bit) ≠ 0) (by simpa only [changedIndex, base, if_neg ne] using h)
  · by_contra miss
    have eq : observe read s (base i) = observe read s (changedBit i) := by
      apply observe_eq_iff.mpr
      intro k hk
      cases k with
      | none => rfl
      | some j =>
        have ne : j ≠ i := fun e => miss (e ▸ hk)
        change (if j = i then (0 : Bit) else 1) = 1
        exact if_neg ne
    exact (one_ne_zero : (1 : Bit) ≠ 0) (((valid_iff _ _).mp (same _ eq)).mp yes)

end SHIGURE.Query.Selected
