import Formal.SHIGURE.Part6.RepairObservation.Linear.Optimal

/-! # Weighted observations of two independent coordinates

## Implementation notes

For Theorem 21.21 use the equation h = v(true). A decision can always
return true. A numerical output requires the true coordinate at its
actual weight, even if the other coordinate is free. Keeping only the
other coordinate makes correction impossible to determine at any price.
-/

namespace SHIGURE.Correction.WeightedExamples

open Query Query.Decision
open scoped NNReal ENNReal

variable (k : Type*) [Field k]

/-- Two independent readings on the same input family. -/
abbrev read : Bool → (Bool → k) →ₗ[k] k := fun j => LinearMap.proj j

/-- A correction which is always possible but depends on one coordinate. -/
abbrev equation : Correction k (Bool → k) k k := ⟨LinearMap.id, read k true, 0⟩

/-- Every direction is allowed when no information is known in advance. -/
theorem shape (x : (Set.univ : Set (Bool → k))) (v : Bool → k) :
    v ∈ (Set.univ : Set (Bool → k)) ↔ v - x.val ∈ (⊤ : Submodule k (Bool → k)) :=
  ⟨fun _ => Submodule.mem_top, fun _ => Set.mem_univ _⟩

/-- The zero input supplies the soluble point in the lower bound. -/
theorem origin : (equation k).Solvable 0 := ⟨_, rfl⟩

/-- The displacement supported on the true coordinate refutes every set
missing this coordinate, including the singleton containing only false. -/
theorem covers_iff_true (s : Finset Bool) :
    covers (read k) ⊤ (equation k).B s ↔ true ∈ s := by
  rw [covers_iff]
  constructor
  · intro h
    by_contra he
    let v : Bool → k := fun i => if i then 1 else 0
    apply one_ne_zero (α := k)
    apply h v Submodule.mem_top
    rintro (_ | _) hi
    · rfl
    · exact (he hi).elim
  · exact fun ht v _ hv => hv true ht

/-- Removing the needed reading makes the optimal numerical cost
infinite even if every available question is free. -/
theorem free_incomplete :
    adaptiveCost (ask Set.univ (fun _ : Bool => read k false))
      (fun v => (equation k).Valid v.val) (fun _ => 0) = ∞ := by
  rw [(equation k).numerical_cost (x := ⟨0, Set.mem_univ _⟩) _ _ (shape k) (origin k),
    minCost_eq_top_iff]
  rintro ⟨s, hs⟩
  have h := (covers_iff _ _ _ s).mp hs (fun i => if i then 1 else 0) Submodule.mem_top
  exact one_ne_zero (α := k) (h fun _ _ => rfl)

/-- Theorem 21.21 with arbitrary, possibly zero, weights. Solvability
costs nothing while the numerical answer costs the exact selected weight. -/
theorem prices (c : Bool → ℝ≥0) :
    adaptiveCost (ask Set.univ (read k)) (fun v => (equation k).Decision v.val) c = 0 ∧
    adaptiveCost (ask Set.univ (read k)) (fun v => (equation k).Valid v.val) c = c true := by
  refine ⟨adaptiveCost_zero _ c true (fun v => ((equation k).decide_true _).mpr ⟨_, rfl⟩), ?_⟩
  rw [(equation k).numerical_cost (x := ⟨0, Set.mem_univ _⟩) _ _ (shape k) (origin k)]
  apply le_antisymm
  · have h := (covers_iff_true k {true}).mpr (Finset.mem_singleton_self _)
    apply (minCost_le c h).trans
    rw [setCost, Finset.sum_singleton]
  · apply le_minCost
    intro s hs
    exact Finset.single_le_sum (f := fun j => (c j : ℝ≥0∞))
      (fun _ _ => bot_le) ((covers_iff_true k s).mp hs)

end SHIGURE.Correction.WeightedExamples
