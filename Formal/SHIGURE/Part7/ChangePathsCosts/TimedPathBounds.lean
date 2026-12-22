import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathSearch

/-! # Minimization over lengths at most a given bound (Theorem E.6)

## Implementation notes

There is a separate primitive traversal and test at each length, including length
zero. The dependent sum retains the length of every returned path. We compare
the exact values at the different lengths and retain all tied lists. No extra
rule, stationary transition, or extension to the largest length is required.
-/

namespace SHIGURE.TimedPaths

open Finset CategoryTheory SHIGURE.Observation SHIGURE.FiniteDetermination.Search
  SHIGURE.TreeOptimization

universe u w wh e eh j q

namespace Lengths

variable {n : ℕ} {A : Fin (n + 1) → Type u}

/-- Retain all winners at all minimizing lengths, keeping their true length as a tag. -/
def merge (out : ∀ i, Value × List (A i)) : Value × List (Σ i, A i) :=
  let best := univ.inf fun i => (out i).1
  (best, (List.finRange (n + 1)).flatMap fun i =>
    if (out i).1 = best then (out i).2.map (Sigma.mk i) else [])

/-- The second supplement of E.6 compares precisely the n+1 computed values. -/
theorem merge_value (out : ∀ i, Value × List (A i)) :
    (merge out).1 = univ.inf fun i => (out i).1 := rfl

/-- Membership retains both the minimizing length and the original choice at that length. -/
theorem mem_merge_iff (out : ∀ i, Value × List (A i)) (i : Fin (n + 1)) (x : A i) :
    (⟨i, x⟩ : Σ k, A k) ∈ (merge out).2 ↔
      (out i).1 = (merge out).1 ∧ x ∈ (out i).2 := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
    split at hj
    · rename_i he
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hj
      cases hyx
      exact ⟨he, hy⟩
    · contradiction
  · rintro ⟨he, hx⟩
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    rw [if_pos (show (out i).1 = univ.inf (fun k => (out k).1) from he)]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

variable (e : ∀ i, Enumeration (A i)) {P : ∀ i, A i → Prop}
    (s : ∀ i, Scan (P i)) (c : ∀ i, A i → ℚ≥0)

/-- Execute the separate searches before combining their results. -/
def solve : Value × List (Σ i, A i) :=
  merge fun i => solveScan (e i) (s i) (c i)

/-- Empty at every length is equivalent to the value infinity for the bounded problem. -/
theorem solve_eq_top_iff :
    (solve e s c).1 = ⊤ ↔ ¬ ∃ i x, P i x := by
  rw [solve, merge_value, Finset.inf_eq_top_iff]
  simp only [mem_univ, forall_true_left, solveScan_eq_top_iff, not_exists]

/-- The bounded objective is no larger than any legal choice at any admitted length. -/
theorem solve_le (i : Fin (n + 1)) (x : A i) (hx : P i x) :
    (solve e s c).1 ≤ (c i x : Value) := by
  rw [solve, merge_value]
  exact Finset.inf_le_of_le (mem_univ i) (solveScan_le (e i) (s i) (c i) x hx)

/-- Theorem E.6, second supplement. All global ties survive, even at different lengths. -/
theorem mem_solve_iff (i : Fin (n + 1)) (x : A i) :
    (⟨i, x⟩ : Σ k, A k) ∈ (solve e s c).2 ↔
      P i x ∧ ∀ j y, P j y → c i x ≤ c j y := by
  rw [solve, mem_merge_iff, mem_solveScan_iff]
  constructor
  · rintro ⟨he, hx, hc⟩
    exact ⟨hx, fun j y hy => WithTop.coe_le_coe.mp
      ((hc.trans he).le.trans (solve_le e s c j y hy))⟩
  · rintro ⟨hx, h⟩
    have hl : (c i x : Value) ≤ (solve e s c).1 := by
      rw [solve, merge_value]
      refine Finset.le_inf fun j _ => ?_
      by_cases ht : (solveScan (e j) (s j) (c j)).1 = ⊤
      · rw [ht]
        exact le_top
      obtain ⟨y, hy⟩ := (solveScan_nonempty_iff _ _ _).mpr ht
      obtain ⟨hp, he⟩ := (mem_solveScan_iff _ _ _ y).mp hy
      exact (WithTop.coe_le_coe.mpr (h j y hp)).trans he.le
    have hm : (solve e s c).1 ≤ (solveScan (e i) (s i) (c i)).1 := by
      rw [solve, merge_value]
      exact Finset.inf_le (mem_univ i)
    have hu := solveScan_le (e i) (s i) (c i) x hx
    exact ⟨le_antisymm (hu.trans hl) hm, hx, le_antisymm (hl.trans hm) hu⟩

/-- Whenever one length has a legal choice the comparison returns a tagged minimizer. -/
theorem solve_nonempty_iff :
    (∃ x, x ∈ (solve e s c).2) ↔ (solve e s c).1 ≠ ⊤ := by
  constructor
  · rintro ⟨⟨i, x⟩, hx⟩ ht
    exact (solve_eq_top_iff e s c).mp ht ⟨i, x, ((mem_solve_iff e s c i x).mp hx).1⟩
  · intro h
    let out := fun i => solveScan (e i) (s i) (c i)
    have he : univ.inf (fun i => (out i).1) ≤ (solve e s c).1 := le_rfl
    obtain ⟨i, hi, hl⟩ := (Finset.inf_le_iff (lt_top_iff_ne_top.mpr h)).mp he
    have hm : (out i).1 = (solve e s c).1 :=
      le_antisymm hl (Finset.inf_le hi)
    obtain ⟨x, hx⟩ := (solveScan_nonempty_iff (e i) (s i) (c i)).mpr (hm.symm ▸ h)
    exact ⟨⟨i, x⟩, (mem_merge_iff out i x).mpr ⟨hm, hx⟩⟩

end Lengths

namespace PathTable

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} [DecidableEq J] {Q : Type q} [Fintype Q]
    {S T : E ⥤ W} {n : ℕ} {pos : ∀ i : Fin (n + 1), J → Fin (i.val + 1)}
    {fixed : ∀ _ : Fin (n + 1), J → W}
    (pins : Enumeration J) (states : Enumeration W) (rules : Enumeration E)
    (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    {P : ∀ i : Fin (n + 1), PathTable S T i.val (pos i) (fixed i) → Prop}
    (s : ∀ i, Scan (P i)) (c : Q → E → ℚ≥0)

/-- Run the original primitive time-indexed search for every length zero through n. -/
def bounded : Value × List (Σ i : Fin (n + 1), PathTable S T i.val (pos i) (fixed i)) :=
  Lengths.merge fun i => search pins states rules arrows (s i) c

/-- Exact criterion for the retained path tables, using their original predicates and fees. -/
theorem mem_bounded_iff (i : Fin (n + 1)) (x : PathTable S T i.val (pos i) (fixed i)) :
    (⟨i, x⟩ : Σ k : Fin (n + 1), PathTable S T k.val (pos k) (fixed k)) ∈
      (bounded pins states rules arrows s c).2 ↔
      P i x ∧ ∀ j y, P j y → cost c x ≤ cost c y :=
  Lengths.mem_solve_iff
    (fun k => enumerate S T k.val (pos k) (fixed k) pins states rules arrows)
    s (fun _ => cost c) i x

/-- Failure at every permitted length gives the empty minimum. -/
theorem bounded_eq_top_iff :
    (bounded pins states rules arrows s c).1 = ⊤ ↔ ¬ ∃ i x, P i x :=
  Lengths.solve_eq_top_iff
    (fun k => enumerate S T k.val (pos k) (fixed k) pins states rules arrows)
    s (fun _ => cost c)

end PathTable

end SHIGURE.TimedPaths
