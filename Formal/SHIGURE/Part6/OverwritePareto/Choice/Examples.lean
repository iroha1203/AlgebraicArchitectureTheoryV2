import Formal.SHIGURE.Part6.OverwritePareto.Choice.Algorithm
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Strategy

/-! # Distinguishing three kinds of observation fiber

## Implementation notes

For the second class of Theorem 21.34, two rows force different
actual edge sets. The third row admits no replacement at all. An empty
observation has no common answer, while one reading determines the
required pair or the correct failure answer. Extending the permission
set also shows why Theorem 21.32 must check previous failures. A scalar
integer example tests the simultaneous solver on incompatible rows.
-/

namespace SHIGURE.Overwrite.Choice.Examples

open Query Query.Decision Matrix

/-- The replacement value records whether the single edge is overwritten. -/
def flag (k : Finset Unit) : Bool := decide (() ∈ k)

/-- Two inputs require opposite edge choices, and the last is unsolvable. -/
def condition (k : Finset Unit) (x : Option Bool) (a : Bool) : Prop :=
  x = some (flag k) ∧ a = flag k

/-- The edge and its actual value must both be correct. -/
theorem condition_pair :
    condition {()} (some true) true ∧ ¬ condition ∅ (some true) true ∧
      ¬ condition {()} (some true) false := by
  exact ⟨⟨rfl, rfl⟩, fun h => Bool.noConfusion (Option.some.inj h.1),
    fun h => Bool.noConfusion h.2⟩

/-- Definition 21.31. The successful and unsuccessful answer types
have opposite validity on a solvable input and an unsolvable one. -/
theorem validity_pair :
    valid condition {()} (some true) (some ⟨{()}, true⟩) ∧
      ¬ valid condition {()} none (some ⟨{()}, true⟩) ∧
      valid condition {()} none none ∧ ¬ valid condition {()} (some true) none := by
  have good : valid condition {()} (some true) (some ⟨{()}, true⟩) :=
    valid_some.mpr ⟨le_rfl, by decide, by decide⟩
  refine ⟨good, fun h => ?_, valid_none.mpr ?_, fun h =>
    valid_none.mp h (solv_iff_some.mpr ⟨_, good⟩)⟩
  · cases (valid_some.mp h).2.1
  · rintro ⟨k, _, a, he, _⟩
    cases he

/-- Theorem 21.32. The newly solvable row refutes preservation of its
old failure answer, even though every successful choice persists. -/
theorem new_row :
    some true ∉ solv condition ∅ ∧ some true ∈ solv condition {()} ∧
      ¬ (∀ x z, valid condition ∅ x z → valid condition {()} x z) := by
  have old : some true ∉ solv condition ∅ := by
    rintro ⟨k, hk, _, h, _⟩
    have e : k = ∅ := le_antisymm hk (Finset.empty_subset _)
    subst k
    exact Bool.false_ne_true (Option.some.inj h).symm
  have fresh := solv_iff_some.mpr (show ∃ r, valid condition {()} (some true) (some r)
    from ⟨_, validity_pair.1⟩)
  exact ⟨old, fresh, fun f => valid_none.mp (f _ none (valid_none.mpr old)) fresh⟩

/-- A direct simultaneous test of the finite three-row law. -/
def test : SystemSolver (Option Bool) (fun _ : Finset Unit => Bool) :=
  fun k xs => if ∀ x ∈ xs, x = some (flag k) then some (flag k) else none

/-- The positive case computes exactly the simultaneous solution test. -/
theorem test_spec : SolvesSystems condition test where
  none_iff k xs := by
    rw [test]
    split
    · rename_i yes
      exact ⟨fun e => (nomatch e), fun h => (h ⟨flag k, fun x hx => ⟨yes x hx, rfl⟩⟩).elim⟩
    · rename_i no
      exact ⟨fun _ ⟨_, h⟩ => no (fun x hx => (h x hx).1), fun _ => rfl⟩
  sound k xs a h := by
    rw [test] at h
    split at h
    · rename_i yes
      cases h
      exact fun x hx => ⟨yes x hx, rfl⟩
    · cases h

/-- On this singleton, neither a false rejection nor a flipped
coefficient can be certified as a simultaneous equation solver. -/
theorem solver_pair :
    test {()} [some true] = some true ∧
      ¬ (∃ d, SolvesSystems condition d ∧ d {()} [some true] = none) ∧
      ¬ (∃ d, SolvesSystems condition d ∧ d {()} [some true] = some false) := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨d, ok, h⟩
    refine ((ok.none_iff _ _).mp h) ⟨true, ?_⟩
    rw [List.forall_mem_singleton]
    exact condition_pair.1
  · rintro ⟨d, ok, h⟩
    exact condition_pair.2.2 (ok.sound _ _ _ h _ List.mem_cons_self)

/-- Verify the same predicate directly on the actual test, a solver
that rejects every system and one that returns the wrong bit. -/
theorem systems_pair :
    SolvesSystems condition test ∧
      ¬ SolvesSystems condition (fun _ _ => none) ∧
      ¬ SolvesSystems condition (fun _ _ => some false) :=
  ⟨test_spec, fun h => solver_pair.2.1 ⟨_, h, rfl⟩,
    fun h => solver_pair.2.2 ⟨_, h, rfl⟩⟩

/-- The three input rows in a fixed order. -/
def rows : List (Option Bool) := [some false, some true, none]

/-- The sole question reads the whole input. -/
def read (_ : Unit) : Option Bool → Option Bool := id

/-- With no observations, the table has a concrete obstruction. The
solvable rows need incompatible choices of the actual edge set. -/
theorem no_common :
    obstruction test read rows (subsets [()]) [] = some (some false) ∧
      ¬ Selects (observe read ∅) (valid condition {()}) := by
  refine ⟨by decide, ?_⟩
  rw [selects_iff_common]
  intro h
  obtain ⟨z, hz⟩ := h (some true)
  have hnone := hz none (observe_eq_iff.mpr (by simp))
  have htrue := hz (some true) rfl
  cases z with
  | none => exact validity_pair.2.2.2 htrue
  | some r =>
    obtain ⟨k, a⟩ := r
    cases (valid_some.mp hnone).2.1

/-- Theorem 21.34(2). With the single reply, the computed representative
and the selected set and value are recovered directly in each case. -/
theorem three_answers :
    let answer := fun x => respond test read rows (subsets [()]) [()] (record read x [()])
    answer (some false) = (some (some false), some (some ⟨∅, false⟩)) ∧
      answer (some true) = (some (some true), some (some ⟨{()}, true⟩)) ∧
      answer none = (some none, some none) := by
  exact ⟨rfl, rfl, rfl⟩

/-- A one-column integer system prescribing the replacement to equal the input. -/
def scalar : Equations ℤ Unit ℤ where
  rows _ := 1
  cols _ := 1
  matrix _ _ := 1
  rhs _ x _ := x

/-- The effective affine law accepts exactly the requested coefficient. -/
theorem scalar_iff (x : ℤ) (a : Fin 1 → ℤ) :
    scalar.law () x a ↔ a = fun _ => x := by
  change (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ a = (fun _ => x) ↔ _
  rw [Matrix.one_mulVec]

/-- Positive and negative law evaluations on the same proposed replacement. -/
theorem scalar_pair :
    scalar.law () 0 (fun _ => 0) ∧ ¬ scalar.law () 1 (fun _ => 0) := by
  rw [scalar_iff, scalar_iff]
  exact ⟨rfl, fun h => zero_ne_one (congrFun h (0 : Fin 1))⟩

/-- Theorem 21.34(2). Each singleton admits a computed coefficient, but
the stacked equations for inputs zero and one have no common solution. -/
theorem scalar_solver :
    (∀ x, integerSolver scalar () [x] = some (fun _ => x)) ∧
      integerSolver scalar () [0, 1] = none := by
  constructor
  · intro x
    cases e : integerSolver scalar () [x] with
    | none =>
      apply False.elim
      apply ((integerSolver_spec scalar).none_iff () [x]).mp e
      refine ⟨fun _ => x, ?_⟩
      rw [List.forall_mem_singleton, scalar_iff]
      rfl
    | some a =>
      have h := (integerSolver_spec scalar).sound () [x] a e x List.mem_cons_self
      exact congrArg some ((scalar_iff x a).mp h)
  · apply ((integerSolver_spec scalar).none_iff () [0, 1]).mpr
    rintro ⟨a, ha⟩
    have eq := (scalar_iff 0 a).mp (ha 0 List.mem_cons_self)
    exact scalar_pair.2 (eq ▸ ha 1 (by simp))

end SHIGURE.Overwrite.Choice.Examples
