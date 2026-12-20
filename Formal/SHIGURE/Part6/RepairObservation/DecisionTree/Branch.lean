import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Setup

/-! # Realizable replies and termination

## Implementation notes

Theorem 21.20 uses only questions with at least two replies. The image
criterion makes this an effective finite test and gives a cardinality
decrease even for a reply outside the image. The decision tree will
retain children for realized replies only.
-/

namespace SHIGURE.Query.DecisionTree

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- API for choosing a reference execution in a nonterminal state. -/
theorem nonempty_of_not_uniform {p : U → Z} {s : Finset U} (h : ¬ Uniform p s) :
    s.Nonempty := by
  by_contra hn
  exact h (fun x hx => (hn ⟨x, hx⟩).elim)

/-- API for the zero-depth case of the finite recursion. -/
theorem uniform_of_card_zero (p : U → Z) {s : Finset U} (h : s.card ≤ 0) :
    Uniform p s := by
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
  exact fun x hx => (Finset.notMem_empty x hx).elim

variable [∀ j, DecidableEq (A j)]
variable {q : ∀ j : J, U → A j} {s : Finset U} {j : J}

/-- §21.10. A nonsplitting question has predictable replies at this node. -/
theorem uniform_of_not_split (h : ¬ 1 < (replies q s j).card) : Uniform (q j) s := by
  intro x hx y hy
  by_contra ne
  exact h (Finset.one_lt_card.mpr
    ⟨q j x, mem_replies.mpr ⟨x, hx, rfl⟩, q j y, mem_replies.mpr ⟨y, hy, rfl⟩, ne⟩)

/-- §21.10. A split is exactly a nonconstant question on the state. -/
theorem split_iff : 1 < (replies q s j).card ↔ ¬ Uniform (q j) s := by
  constructor
  · intro h hu
    obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp h
    obtain ⟨x, hx, rfl⟩ := mem_replies.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_replies.mp hb
    exact ne (hu x hx y hy)
  · exact fun h => Classical.byContradiction fun hn => h (uniform_of_not_split hn)

/-- API for restricting an enumeration to a child state. -/
theorem fiber_subset (q : ∀ j : J, U → A j) (s : Finset U) (j : J) (a : A j) :
    fiber q s j a ⊆ s :=
  fun _ hx => (mem_fiber.mp hx).1

/-- Theorem 21.20. Every child of an admissible split is strictly smaller. -/
theorem fiber_ssubset (h : 1 < (replies q s j).card) (a : A j) :
    fiber q s j a ⊂ s := by
  refine ⟨fiber_subset q s j a, fun le => ?_⟩
  exact split_iff.mp h (fun _ hx _ hy =>
    (mem_fiber.mp (le hx)).2.trans (mem_fiber.mp (le hy)).2.symm)

/-- Theorem 21.20. A cardinality budget sufficient for the parent leaves
enough depth to compute every recursive call. -/
theorem fiber_card_le {n : ℕ} (hn : s.card ≤ n + 1) (h : 1 < (replies q s j).card) (a : A j) :
    (fiber q s j a).card ≤ n :=
  Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card (fiber_ssubset h a)) hn)

/-- §21.10. The finite maximum is taken only over nonempty children. -/
theorem fiber_nonempty {a : A j} (ha : a ∈ replies q s j) : (fiber q s j a).Nonempty := by
  obtain ⟨x, hx, e⟩ := mem_replies.mp ha
  exact ⟨x, mem_fiber.mpr ⟨hx, e⟩⟩

end SHIGURE.Query.DecisionTree
