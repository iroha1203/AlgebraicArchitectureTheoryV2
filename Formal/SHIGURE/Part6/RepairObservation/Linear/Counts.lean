import Formal.SHIGURE.Part6.RepairObservation.Linear.Questions
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count

/-! # The optimal number of additional readings

Theorem 21.6. The count is a supremum over runs of the rule, with
repetitions. The minimum on the right concerns ordinary finite sets.

## Implementation notes

Apply the reference-input lower bound of Chapter 20 to a solvable
input. The upper bound uses the kernel criterion on every actual
observation fiber. Only the sets in the minimum need to be finite.
-/

namespace SHIGURE.Correction

open Query Query.Decision

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)
variable {J : Type*} {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
  {F : Set V} {N : Submodule R V} (q : ∀ j, V →ₗ[R] A j)
  (shape : ∀ x : F, ∀ v : V, v ∈ F ↔ v - x.val ∈ N)
  {x : F} (sol : E.Solvable x.val)

include shape sol in
/-- Theorem 21.4 for a possibly infinite product of observations. -/
theorem decides_iff (s : Set J) :
    Selects (observe (ask F q) s) (fun x => E.Decision x.val) ↔
      N ⊓ (measurement q s).ker ≤ E.direction.ker :=
  E.decision_kernel shape (measurement q s) sol

include shape sol in
/-- A concrete numerical answer on the same product of observations. -/
theorem corrects_iff (s : Set J) :
    Selects (observe (ask F q) s) (fun x => E.Valid x.val) ↔
      N ⊓ (measurement q s).ker ≤ E.B.ker :=
  E.numerical_kernel shape (measurement q s) sol

include shape sol in
/-- Theorem 21.6, decision part of (21.7). -/
theorem decision_count :
    adaptiveCount (ask F q) (fun v => E.Decision v.val) =
      minCount (covers q N E.direction) :=
  adaptiveCount_eq_minCount _ _ x _
    (fun s => E.decision_lower shape (measurement q s) sol)
    (fun s => E.decision_upper shape (measurement q s))

include shape sol in
/-- Theorem 21.6, numerical part of (21.7). -/
theorem numerical_count :
    adaptiveCount (ask F q) (fun v => E.Valid v.val) = minCount (covers q N E.B) :=
  adaptiveCount_eq_minCount _ _ x _
    (fun s => E.numerical_lower shape (measurement q s) sol)
    (fun s => E.numerical_upper shape (measurement q s))

include shape sol in
/-- A correct adaptive decision rule gives a finite sufficient set
from a single terminating run, even for an infinite menu. -/
theorem decision_procedure :
    (∃ r, Correct (ask F q) (fun v => E.Decision v.val) r) ↔
      ∃ s, covers q N E.direction s :=
  exists_correct_iff _ _ x _
    (fun s => E.decision_lower shape (measurement q s) sol)
    (fun s => E.decision_upper shape (measurement q s))

include shape sol in
/-- The analogous finite stopping criterion for concrete outputs. -/
theorem numerical_procedure :
    (∃ r, Correct (ask F q) (fun v => E.Valid v.val) r) ↔
      ∃ s, covers q N E.B s :=
  exists_correct_iff _ _ x _
    (fun s => E.numerical_lower shape (measurement q s) sol)
    (fun s => E.numerical_upper shape (measurement q s))

include shape sol in
/-- Infinite optimal value in the decision problem is exactly nonexistence
of a rule that stops and answers correctly at every input. -/
theorem decision_top :
    adaptiveCount (ask F q) (fun v => E.Decision v.val) = ⊤ ↔
      ¬ ∃ r, Correct (ask F q) (fun v => E.Decision v.val) r := by
  rw [E.decision_count q shape sol, minCount_eq_top_iff, E.decision_procedure q shape sol]

include shape sol in
/-- Infinite optimal value in the numerical problem has the same meaning. -/
theorem numerical_top :
    adaptiveCount (ask F q) (fun v => E.Valid v.val) = ⊤ ↔
      ¬ ∃ r, Correct (ask F q) (fun v => E.Valid v.val) r := by
  rw [E.numerical_count q shape sol, minCount_eq_top_iff, E.numerical_procedure q shape sol]

/-- All inputs impossible. The actual zero-query rules answer false and none. -/
theorem impossible_counts (h : ∀ v : F, ¬ E.Solvable v.val) :
    adaptiveCount (ask F q) (fun v => E.Decision v.val) = 0 ∧
    adaptiveCount (ask F q) (fun v => E.Valid v.val) = 0 :=
  ⟨adaptiveCount_zero _ false (fun x => (E.decide_false _).mpr (h x)),
    adaptiveCount_zero _ none (fun x => h x)⟩

/-- Empty input gives two zero suprema and there is no possible record,
including for the empty list of questions. -/
theorem empty_counts (F : Set V) [IsEmpty F] :
    adaptiveCount (ask F q) (fun v => E.Decision v.val) = 0 ∧
    adaptiveCount (ask F q) (fun v => E.Valid v.val) = 0 ∧
      ∀ s, Set.range (observe (ask F q) s) = ∅ := by
  obtain ⟨a, b⟩ := E.impossible_counts (F := F) q (fun v => isEmptyElim v)
  refine ⟨a, b, fun s => ?_⟩
  exact Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ => isEmptyElim x

end SHIGURE.Correction
