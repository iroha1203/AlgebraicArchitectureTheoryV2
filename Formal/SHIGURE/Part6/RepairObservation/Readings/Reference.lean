import Formal.SHIGURE.Part6.RepairObservation.Readings.Ledger
import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts

/-! # A value now or an operation to be evaluated later

Example 21.8. The two output types give different optimal counts on
the same input family with exactly the same available question.

## Implementation notes

The expression is an executable function of a primitive operation.
Its body is evaluated only upon application. For the numerical task
we give a history rule and a lower bound against every adaptive rule.
-/

namespace SHIGURE.Correction.Compact

open Query.Decision SemanticChanges.CompletionCandidates

universe u
variable {R : Type u} [CommRing R]

/-- The only allowed probe reads the first coordinate at the zero state. -/
def question (R : Type u) [CommRing R] (_ : Unit) : R →ₗ[R] R :=
  LinearMap.id

/-- Identification with a primitive evaluation, including the basis. -/
theorem question_apply (v : R) : question R () v = candidate v 0 0 := (reply v).symm

/-- Solvability is unconditional. -/
theorem soluble (v : R) : (system R).Solvable v :=
  ⟨-v, (valid v _).mpr rfl⟩

/-- The obstacle vanishes on every input. -/
theorem obstruction_zero (v : R) : (system R).obstruction v = 0 :=
  ((system R).solvable_iff v).mp (soluble v)

/-- No evaluation is needed for the decision. -/
theorem decision_count (R : Type u) [CommRing R] :
    adaptiveCount (ask Set.univ (question R)) (fun v => (system R).Decision v.val) = 0 :=
  adaptiveCount_zero _ true (fun v => ((system R).decide_true _).mpr (soluble v.val))

/-- The reference expression itself contains no unknown coefficient. -/
def expression (op : (Fin 2 → R) → Fin 2 → R) : R := -op 0 0

/-- Evaluating the expression computes exactly the unique numerical answer. -/
theorem evaluate (v : R) : expression (candidate v) = -v := by
  rw [expression, reply]

/-- Submitting the expression leaves the primitive evaluation for later. -/
theorem expression_count (R : Type u) [CommRing R] :
    adaptiveCount (ask Set.univ (question R))
      (fun v (e : ((Fin 2 → R) → Fin 2 → R) → R) =>
        (system R).Valid v.val (some (e (candidate v.val)))) = 0 :=
  adaptiveCount_zero _ expression (fun v => (valid _ _).mpr (evaluate v.val))

/-- Upon evaluation we obtain the same operation at every native state. -/
theorem actual (lam v : R) (s : Fin 2 → R) :
    adjust (expression (candidate v)) (candidate v s) =
      (ledgerSplitData lam v).val.step R .compact s 1 := by
  rw [evaluate, repaired]

/-- The numerical procedure performs the evaluation immediately. -/
def procedure (R : Type u) [CommRing R] : Rule (fun _ : Unit => R) (Option R)
  | [] => some (.inl ())
  | entry :: _ => some (.inr (some (-entry.2)))

/-- Exactly one primitive evaluation is made on each input. -/
theorem run (v : (Set.univ : Set R)) :
    Runs (ask Set.univ (question R)) (procedure R) v [] [()]
      (some (expression (candidate v.val))) ∧
      (system R).Valid v.val (some (expression (candidate v.val))) := by
  rw [evaluate]
  exact ⟨.ask rfl (.stop rfl), (valid _ _).mpr rfl⟩

/-- The one-step rule is optimal over every nontrivial coefficient ring. -/
theorem numerical_count (R : Type u) [CommRing R] [Nontrivial R] :
    adaptiveCount (ask Set.univ (question R)) (fun v => (system R).Valid v.val) = 1 := by
  apply le_antisymm
  · exact adaptiveCount_le_of_runs (procedure R) fun v =>
      ⟨[()], _, (run v).1, (run v).2, by decide⟩
  · have shape : ∀ x : (Set.univ : Set R), ∀ v : R,
        v ∈ (Set.univ : Set R) ↔ v - x.val ∈ (⊤ : Submodule R R) :=
      fun _ _ => iff_of_true trivial Submodule.mem_top
    rw [Correction.numerical_count _ _ shape (x := ⟨0, trivial⟩) (soluble 0)]
    apply le_minCount
    intro s hs
    have hn : s.Nonempty := by
      by_contra h
      have he := (covers_iff _ _ _ _).mp hs 1 Submodule.mem_top
        (fun j hj => (h ⟨j, hj⟩).elim)
      exact one_ne_zero (neg_eq_zero.mp he)
    exact_mod_cast Finset.card_pos.mpr hn

end SHIGURE.Correction.Compact
