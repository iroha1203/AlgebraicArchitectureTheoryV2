import Mathlib.Data.Finset.Basic
import Mathlib.Order.Monotone.Basic

/-! # Iterated removal of sufficient readings

Theorem 20.25, the deletion procedure also used in Proposition 20.26.

## Implementation notes

An attempted deletion is made permanent exactly when the remaining
selection still passes. A single pass suffices by monotonicity. The
proof uses only the test and the actual list of candidate labels, which
can be empty or contain repetitions.
-/

namespace SHIGURE.LocalVisibility.Supplement

universe j
variable {J : Type j} [DecidableEq J] (P : Finset J → Prop) (test : DecidablePred P)

/-- Starting at a passing set, try deleting each listed index in turn. -/
def prune : List J → Finset J → Finset J
  | [], s => s
  | j :: js, s =>
    match test (s.erase j) with
    | isTrue _ => prune js (s.erase j)
    | isFalse _ => prune js s

/-- The pass only removes indices, regardless of whether the initial
selection was sufficient. -/
theorem prune_subset (js : List J) (s : Finset J) : prune P test js s ⊆ s := by
  induction js generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons j js ih =>
    rw [prune]
    cases test (s.erase j) with
    | isTrue h => exact Finset.Subset.trans (ih _) (Finset.erase_subset _ _)
    | isFalse h => exact ih _

/-- No deletion invalidates a previously passing choice. -/
theorem prune_passes (js : List J) (s : Finset J) (hs : P s) :
    P (prune P test js s) := by
  induction js generalizing s with
  | nil => exact hs
  | cons j js ih =>
    rw [prune]
    cases test (s.erase j) with
    | isTrue h => exact ih _ h
    | isFalse h => exact ih _ hs

/-- Every visited index that survives is essential, including those
that were tested before subsequent successful deletions. -/
theorem prune_essential (mono : Monotone P) (js : List J) (s : Finset J)
    (k : J) (hk : k ∈ js) (h : k ∈ prune P test js s) :
    ¬ P ((prune P test js s).erase k) := by
  induction js generalizing s with
  | nil => cases hk
  | cons j js ih =>
    rw [prune] at h ⊢
    cases he : test (s.erase j) with
    | isTrue ht =>
      rw [he] at h
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact (Finset.notMem_erase _ _ ((prune_subset P test js _) h)).elim
      · exact ih _ hk' h
    | isFalse hf =>
      rw [he] at h
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact fun hp => hf (mono (Finset.erase_subset_erase _ (prune_subset P test js s)) hp)
      · exact ih _ hk' h

end SHIGURE.LocalVisibility.Supplement
