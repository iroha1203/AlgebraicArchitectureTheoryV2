import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! # Cancellation in the prism identity (C.1)

Both arrays already include signs. After k rows the only unpaired
terms are the first face, the next diagonal face and the first k
entries of the preceding row of the second array.
-/

namespace SHIGURE.Transitivity.Prism
open Finset
variable {M : Type*} [AddCommGroup M] (n : ℕ) (U V : ℕ → ℕ → M)
  (inner : ∀ i, i < n → U i (i+1) = -U (i+1) (i+1))
  (low : ∀ i j, j ≤ i → i < n → U (i+1) j = -V i j)
  (high : ∀ i j, i ≤ j → j < n → U i (j+2) = -V i (j+1))

include low in
/-- All terms before the diagonal pair with the previous row. -/
private theorem initial (k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ range k, U k j = -∑ j ∈ range k, V (k-1) j := by
  cases k with
  | zero => simp
  | succ k =>
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => low k j (Nat.le_of_lt_succ (mem_range.mp hj)) hk

include high in
/-- All terms after the two middle faces pair with the current row. -/
private theorem finalPart (k : ℕ) :
    ∑ j ∈ range (n-k), U k (k+2+j) = -∑ j ∈ range (n-k), V k (k+1+j) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show k+2+j = k+j+2 by omega, show k+1+j = k+j+1 by omega]
  exact high k (k+j) (by omega) (by omega)

include inner low high in
/-- The uncancelled part after the first k rows. -/
private theorem partialRows (k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range k, ∑ j ∈ range (n+2), U i j) +
      (∑ i ∈ range k, ∑ j ∈ range (n+1), V i j) =
    U 0 0 - U k k + ∑ j ∈ range k, V (k-1) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ (fun i => ∑ j ∈ range (n+1), V i j),
      add_add_add_comm, ih (by omega)]
    have eu : ∑ j ∈ range (n+2), U k j =
        (∑ j ∈ range (k+2), U k j) + ∑ j ∈ range (n-k), U k (k+2+j) := by
      simpa only [show k+2+(n-k) = n+2 by omega] using sum_range_add (U k) (k+2) (n-k)
    have ev : ∑ j ∈ range (n+1), V k j =
        (∑ j ∈ range (k+1), V k j) + ∑ j ∈ range (n-k), V k (k+1+j) := by
      simpa only [show k+1+(n-k) = n+1 by omega] using sum_range_add (V k) (k+1) (n-k)
    rw [eu, ev, sum_range_succ (U k) (k+1), sum_range_succ (U k) k,
      initial n U V low k (by omega), inner k hk, finalPart n U V high k, Nat.add_sub_cancel]
    abel

include inner low high in
/-- Cancellation of the two signed arrays leaves exactly the two outer faces. -/
theorem cancel_rows :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+2), U i j) +
      (∑ i ∈ range n, ∑ j ∈ range (n+1), V i j) = U 0 0 + U n (n+1) := by
  rw [sum_range_succ, add_right_comm, partialRows n U V inner low high n le_rfl,
    sum_range_succ (U n) (n+1), sum_range_succ (U n) n, initial n U V low n le_rfl]
  abel

end SHIGURE.Transitivity.Prism
