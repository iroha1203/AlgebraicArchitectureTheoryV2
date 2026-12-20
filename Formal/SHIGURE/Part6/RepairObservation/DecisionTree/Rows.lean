import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Algorithm

/-! # Enumerating compatible candidates from primitive data

## Implementation notes

Setting 21.19 starts from a finite list of data, a test of the primitive
laws and the known information. The output and the typed readouts are
evaluated on the surviving rows. Equal candidates can be represented
more than once. The search keeps the original list as an enumeration,
since every recursive decision problem uses only a subset of it.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNRat NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z} [DecidableEq U]

/-- Setting 21.19. Keep exactly the raw rows passing both input tests. -/
def candidates (data : List U) (law known : U → Bool) : Finset U :=
  (data.filter (fun x => law x && known x)).toFinset

/-- Setting 21.19. Membership does not depend on the number of copies of a row. -/
theorem mem_candidates {data : List U} {law known : U → Bool} {x : U} :
    x ∈ candidates data law known ↔ x ∈ data ∧ law x = true ∧ known x = true := by
  rw [candidates, List.mem_toFinset, List.mem_filter, Bool.and_eq_true]

/-- API for using all primitive rows as the enumeration for the filtered problem. -/
theorem candidates_covered (data : List U) (law known : U → Bool) :
    ∀ x ∈ candidates data law known, x ∈ data :=
  fun _ hx => (mem_candidates.mp hx).1

variable [DecidableEq J] [DecidableEq Z] [∀ j, DecidableEq (A j)]
variable {data : List U} {law known : U → Bool} {q : ∀ j : J, U → A j}
variable {p : U → Z} {c : J → ℚ≥0} {js : List J}

/-- Settings 21.19 and Theorem 21.20. Evaluate the complete optimizer directly on
primitive data. A negative result means that no procedure can classify the rows
which satisfy the primitive laws and the known information. -/
theorem solve_candidates_failure_iff (cols : ∀ j, j ∈ js) :
    (∃ x y, solve q p c data js (candidates data law known) = .inl (x, y)) ↔
      ¬ ∃ r, Correct (restricted q (candidates data law known))
        (goal p (candidates data law known)) r :=
  solve_failure_iff (candidates_covered data law known) cols

/-- Theorem 21.20. On success the reported prices are exact and executing the
tree uses only the actual replies on the compatible input. -/
theorem solve_candidates_positive (cols : ∀ j, j ∈ js) {ks : List J}
    {a : ℚ≥0} {b : WithTop ℚ≥0} {tree : Tree A Z}
    (e : solve q p c data js (candidates data law known) = .inr (ks, a, b, tree)) :
    interpret realWeight (a : WithTop ℚ≥0) =
        staticValue q p (realWeight ∘ c) (candidates data law known) ∧
      interpret realWeight b = value q p (realWeight ∘ c) (candidates data law known) ∧
      ∀ x ∈ data, law x = true → known x = true →
        execute tree.compile (fun j => q j x) [] (candidates data law known).card =
          some (p x) := by
  obtain ⟨_, _, _, hs, _, ha, _, _, run⟩ :=
    solve_positive (candidates_covered data law known) cols e
  exact ⟨hs, ha, fun x hx hl hk => run x (mem_candidates.mpr ⟨hx, hl, hk⟩)⟩

end SHIGURE.Query.DecisionTree
