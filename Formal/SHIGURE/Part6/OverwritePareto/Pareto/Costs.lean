import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Feasible
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Rational

/-! # Scope costs and actual observation costs

## Implementation notes

Theorem 21.34 uses the product order on pairs of nonnegative rationals.
The first coordinate belongs to the selected scope, fixed before querying.
The second is the sum of the costs of the chosen columns. The conversion
to the extended nonnegative reals connects this sum with the unrestricted
static objective in §21.10. Charging the scope separately allows its
indices to denote either permission sets or prescribed replacement sets.
-/

namespace SHIGURE.Overwrite.Pareto

open Query Query.Decision Query.DecisionTree
open scoped NNRat NNReal ENNReal

universe u i w e z
variable {U : Type u} {J : Type i} {A : J → Type w} {S : Type e} {Z : S → Type z}

/-- Theorem 21.34. Scope and query costs, with the componentwise order. -/
abbrev Price := ℚ≥0 × ℚ≥0

/-- Theorem 21.34. All costs realized by sufficient pairs of a scope and
a static query set. Sufficiency uses one valid answer per observation. -/
def attainable (q : ∀ j, U → A j) (valid : ∀ s, U → Z s → Prop) (w : S → ℚ≥0)
    (c : J → ℚ≥0) : Set Price :=
  {x | ∃ s, ∃ t : Finset J, Selects (observe q t) (valid s) ∧ (w s, rationalCost c t) = x}

/-- Compare exact rational prices with the extended cost in Setting 21.19. -/
noncomputable def extend (a : ℚ≥0) : ℝ≥0∞ := realWeight a

/-- API for transferring order comparisons in both directions. -/
theorem extend_le {a b : ℚ≥0} : extend a ≤ extend b ↔ a ≤ b :=
  ENNReal.coe_le_coe.trans NNRat.cast_le

/-- API for transferring equality of the original rational prices. -/
theorem extend_injective : Function.Injective extend :=
  fun _ _ e => le_antisymm (extend_le.mp e.le) (extend_le.mp e.ge)

/-- The price of every finite set is exactly the static charge of §21.10. -/
theorem extend_cost (c : J → ℚ≥0) (t : Finset J) :
    extend (rationalCost c t) = setCost (realWeight ∘ c) t :=
  interpret_rationalCost c t

variable [DecidableEq J]

/-- Theorem 21.34. Evaluate both costs from the actual returned schedule. -/
def Plan.price (w : S → ℚ≥0) (c : J → ℚ≥0) (p : Plan A Z) : Price :=
  (w p.scope, rationalCost c p.questions.toFinset)

/-- For a schedule without repeated questions, each execution pays the
set price in Theorem 21.34. This includes zero prices. -/
theorem runCost_eq_extend (c : J → ℚ≥0) {js : List J} (h : js.Nodup) :
    runCost (realWeight ∘ c) js = extend (rationalCost c js.toFinset) := by
  rw [extend_cost]
  exact (List.sum_toFinset (fun j => (realWeight (c j) : ℝ≥0∞)) h).symm

variable {q : ∀ j, U → A j} {valid : ∀ s, U → Z s → Prop}
variable {oracle : Solver A Z} {p : Plan A Z}

/-- Theorem 21.34. Every accepted plan realizes a sufficient price pair. -/
theorem Solves.attainable (h : Solves q valid oracle)
    (e : oracle p.scope p.questions = some p.finish) (w : S → ℚ≥0) (c : J → ℚ≥0) :
    p.price w c ∈ attainable q valid w c :=
  ⟨p.scope, p.questions.toFinset, (h.some_iff _ _).mp ⟨_, e⟩, rfl⟩

/-- Theorem 21.34. The actual decoder returns a valid concrete output
using the quoted observation cost at every candidate input. -/
theorem Solves.realize (h : Solves q valid oracle)
    (e : oracle p.scope p.questions = some p.finish) (hn : p.questions.Nodup)
    (w : S → ℚ≥0) (c : J → ℚ≥0) (x : U) :
    ∃ z, Runs q p.rule x [] p.questions z ∧
      Decision.execute p.rule (fun j => q j x) [] p.questions.length = some z ∧
      valid p.scope x z ∧ runCost (realWeight ∘ c) p.questions = extend (p.price w c).2 := by
  obtain ⟨z, run, answer, ok⟩ := h.execute e x
  exact ⟨z, run, answer, ok, runCost_eq_extend c hn⟩

end SHIGURE.Overwrite.Pareto
