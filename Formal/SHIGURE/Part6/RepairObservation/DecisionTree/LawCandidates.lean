import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.LawEvaluation
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Rows

/-! # Optimizing on primitive models compatible with known data

Setting 21.19 and Theorem 21.20.

## Implementation notes

A row may name a structure on carriers of its own. Its index, readouts
and required output suffice for the tree optimizer, so equality of
structures is never needed. Only laws and carrier values are enumerated
inside a row. The final executor uses just the answers to its questions.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNRat NNReal ENNReal

universe i u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z} {P : Theory.{i}}
  (names : List P.LawName) {M : U → Structure P.signature} (T : ∀ x, PrimitiveTable (M x))
  (cover : ∀ n, n ∈ names) (full : ∀ x s (y : (M x).carrier s), y ∈ (T x).values s)

/-- Evaluate every required primitive law on the given row. -/
def checkTheory (x : U) : Bool :=
  names.all fun n => (T x).law (P.law n)

include cover full in
/-- Complete tables test Chapter 1 satisfaction with all its quantifiers. -/
theorem checkTheory_iff (x : U) :
    checkTheory (P := P) names T x = true ↔ P.Holds (M x) := by
  rw [checkTheory, List.all_eq_true, P.holds_iff]
  exact forall_congr' fun n =>
    (imp_iff_right (cover n)).trans ((T x).law_iff (full x) (P.law n))

variable [DecidableEq U] (data : List U) (known : U → Bool)
local notation "test" => checkTheory (P := P) names T

include cover full in
/-- The exact candidate set for the input theory and the known information. -/
theorem mem_models (x : U) :
    x ∈ candidates data test known ↔ x ∈ data ∧ P.Holds (M x) ∧ known x = true := by
  rw [mem_candidates, checkTheory_iff names T cover full]

variable [DecidableEq J] [DecidableEq Z] [∀ j, DecidableEq (A j)]
  (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℚ≥0) (js : List J) (cols : ∀ j, j ∈ js)

include cover full cols

/-- A negative result identifies genuine models with different outputs
and identical replies to all the questions. -/
theorem solve_models_negative {x y : U}
    (e : solve q p c data js (candidates data test known) = .inl (x,y)) :
    (x ∈ data ∧ P.Holds (M x) ∧ known x = true) ∧
      (y ∈ data ∧ P.Holds (M y) ∧ known y = true) ∧
      p x ≠ p y ∧ ∀ j, q j x = q j y := by
  obtain ⟨hx, hy, ne, eq, _⟩ := solve_negative (candidates_covered data test known) cols e
  exact ⟨(mem_models names T cover full data known x).mp hx,
    (mem_models names T cover full data known y).mp hy, ne, eq⟩

/-- On success the exact prices are those on the compatible models,
and execution returns the specified value on every such model. -/
theorem solve_models_positive {ks : List J} {a : ℚ≥0} {b : WithTop ℚ≥0} {tree : Tree A Z}
    (e : solve q p c data js (candidates data test known) = .inr (ks, a, b, tree)) :
    interpret realWeight (a : WithTop ℚ≥0) =
        staticValue q p (realWeight ∘ c) (candidates data test known) ∧
      interpret realWeight b = value q p (realWeight ∘ c) (candidates data test known) ∧
      ∀ x ∈ data, P.Holds (M x) → known x = true →
        execute tree.compile (fun j => q j x) [] (candidates data test known).card =
          some (p x) := by
  obtain ⟨hs, ha, run⟩ := solve_candidates_positive cols e
  exact ⟨hs, ha, fun x hx h hk => run x hx ((checkTheory_iff names T cover full x).mpr h) hk⟩

end SHIGURE.Query.DecisionTree
