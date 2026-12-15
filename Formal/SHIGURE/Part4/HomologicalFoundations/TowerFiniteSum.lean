import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The finite sum on a tower with eventually zero transitions (Appendix C.4)

Implementation notes. We truncate by number of terms, separately at each
stage. The partial sums stabilize before any choice of a common cutoff for
two adjacent stages. No uniform nilpotence or topology is assumed.
-/

noncomputable section

namespace SHIGURE.CountableTower

universe u v
variable {R : Type u} [CommRing R] {M : ℕ → Type v}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  (r : ∀ n, M (n + 1) →ₗ[R] M n)

/-- C.4, the sum from m = n to m = n + length − 1. -/
def partialSolution (z : ∀ n, M n) (n length : ℕ) : M n :=
  ∑ i ∈ Finset.range length, transition r n (Nat.le_add_right n i) (z (n+i))

/-- C.4 finite sum API, append one final term. -/
theorem partialSolution_succ (z : ∀ n, M n) (n k : ℕ) :
    partialSolution r z n (k+1) =
      partialSolution r z n k + transition r n (Nat.le_add_right n k) (z (n+k)) :=
  Finset.sum_range_succ _ _

/-- C.4, removing the first term gives the adjacent sum after transition. -/
theorem partialSolution_split (z : ∀ n, M n) (n k : ℕ) :
    partialSolution r z n (k+1) = z n + r n (partialSolution r z (n+1) k) := by
  induction k with
  | zero => simp [partialSolution]
  | succ k ih =>
    rw [partialSolution_succ, ih, partialSolution_succ r z (n+1), map_add, add_assoc]
    congr 2
    have aux (m : ℕ) (h : n+1 ≤ m) :
        transition r n (Nat.le_of_succ_le h) (z m) =
          r n (transition r (n+1) h (z m)) := by
      rw [← transition_comp r (Nat.le_succ n) h, transition_succ r (le_refl n)]
      simp
    rw [← aux _ (Nat.le_add_right (n+1) k)]
    have congrTerm (i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) (e : i = j) :
        transition r n hi (z i) = transition r n hj (z j) := by
      subst j
      rfl
    exact congrTerm _ _ _ _ (by omega)

/-- C.4, solve the shift by finite sums whenever each stage eventually receives zero. -/
theorem shift_surjective_of_eventually_zero
    (h : ∀ n, ∃ m, ∃ hn : n ≤ m, ∀ k, ∀ g : m ≤ k,
      transition r n (hn.trans g) = 0) :
    Function.Surjective (shiftDifference r) := by
  intro z
  choose bound hb using h
  have hs (n k : ℕ) (hk : bound n ≤ k) :
      partialSolution r z n k = partialSolution r z n (bound n) := by
    induction hk with
    | refl => rfl
    | @step k hk ih =>
      obtain ⟨hn, he⟩ := hb n
      rw [partialSolution_succ, he _ (Nat.le_trans hk (Nat.le_add_left k n)), LinearMap.zero_apply,
        add_zero, ih]
  refine ⟨fun n => partialSolution r z n (bound n), funext fun n => ?_⟩
  let k := max (bound n) (bound (n+1))
  rw [shiftDifference_apply, ← hs n (k+1) (Nat.le_succ_of_le (le_max_left _ _)),
    ← hs (n+1) k (le_max_right _ _), partialSolution_split, add_sub_cancel_right]

end SHIGURE.CountableTower
