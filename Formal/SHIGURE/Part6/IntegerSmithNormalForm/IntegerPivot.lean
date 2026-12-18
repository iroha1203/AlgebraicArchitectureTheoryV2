import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Axes
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Pivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Shear

/-! # Euclidean pivot reduction over the integers (Lemma 21.24)

## Implementation notes

The sign of the first nonzero pivot is corrected once. Euclidean division
then gives a nonnegative remainder even for negative column entries, whereas
division toward zero could require another sign change. A single row addition
and an exchange put this remainder at the pivot and record both operations
in the left multiplier of (21.16). The measure `Int.natAbs` agrees with the
size of each positive pivot and is well founded on all integers.
-/

namespace SHIGURE.Smith

/-- For the non-divisible entry in Lemma 21.24, subtracting the quotient
times the positive pivot yields a positive remainder of strictly smaller size. -/
private theorem remainder_smaller {a b : ℤ} (ha : 0 < a) (h : ¬ a ∣ b) :
    0 < b + -(b / a) * a ∧ (b + -(b / a) * a).natAbs < a.natAbs := by
  rw [neg_mul, ← sub_eq_add_neg, mul_comm (b / a), ← Int.emod_def]
  have hp := (Int.emod_pos_of_not_dvd h).resolve_left ha.ne'
  exact ⟨hp, Int.natAbs_lt_natAbs_of_nonneg_of_lt hp.le (Int.emod_lt_of_pos b ha)⟩

/-- Implement the column step of `Strategy.improve` in Lemma 21.24.
Non-divisibility ensures the row receiving the multiple differs from the source. -/
private def improveInteger {m n : ℕ} (A : Mat ℤ (m+1) (n+1)) (i : Fin (m+1))
    (ha : 0 < A 0 0) (h : ¬ A 0 0 ∣ A i 0) :
    Result A (fun B => 0 < B 0 0 ∧ (B 0 0).natAbs < (A 0 0).natAbs) := by
  let c : Fin (m+1) → ℤ := Pi.single i (-(A i 0 / A 0 0))
  have hc : c 0 = 0 := Pi.single_eq_of_ne (off_pivot h).symm _
  refine ⟨swapRows (shearRows A 0 c) 0 i,
    (Transform.shearRows A 0 c hc).trans (Transform.swapRows _ 0 i), ?_⟩
  have hi : c i = -(A i 0 / A 0 0) := Pi.single_eq_same _ _
  rw [swapRows_left, shearRows_apply, hi]
  exact remainder_smaller ha h

/-- Integer arithmetic and elementary pivot improvement for (21.16).
The sign unit normalizes every nonzero initial entry of the input matrix. -/
def integerStrategy : Strategy ℤ where
  quot := (· / ·)
  exact_mul := fun _ _ h => Int.ediv_mul_cancel h
  normal := fun a => 0 < a
  factor := fun a => if a < 0 then -1 else 1
  normalize := by
    intro a ha
    rcases lt_or_gt_of_ne ha with hn | hp
    · simp [hn]
    · simp [hp.not_gt, hp]
  nonzero := fun _ ha => ha.ne'
  smaller := fun a b => a.natAbs < b.natAbs
  wf := (measure Int.natAbs).wf
  improve := improveInteger

/-- Read the normalized entries of `integerStrategy` as the positive factors in (21.16). -/
theorem integer_normal (a : ℤ) : integerStrategy.normal a ↔ 0 < a := Iff.rfl

/-- Identify the quotient used in elimination and in the solution formula of Lemma 21.24. -/
theorem integer_quot (a b : ℤ) : integerStrategy.quot a b = a / b := rfl

end SHIGURE.Smith
