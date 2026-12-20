import Formal.SHIGURE.Part6.OverwritePareto.Choice.Scope
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # The cost of unchanged decision procedures

## Implementation notes

Theorem 21.32 uses the history functions of §21.4, with every repetition
charged as in Setting 21.19. The relation on outputs is the only argument
which changes. Keeping the same rule means the executions, their lengths,
their outputs and their costs have literally the same types and values.
No finiteness hypothesis on the input family is required.
The final observation in §21.14 concerns a separate objective in which
the cost of the actual output is charged after the questions. We take
a single supremum over the complete runs to retain the dependence
between the selected set and the preceding observation cost.
-/

namespace SHIGURE.Overwrite.Choice

open Query Query.Decision
open scoped NNReal ENNReal

universe u e v i w
variable {U : Type u} {E : Type e} {V : E → Type v}
variable {law law' : ∀ k, U → V k → Prop} {s t : E}
variable {J : Type i} {A : J → Type w} {q : ∀ j, U → A j}

section Enlarging

variable [Preorder E]

/-- Definition 21.31. A static schedule can choose its replaced set
after the observation, using one common answer on each realized fiber. -/
theorem selects_iff_repairs {b : Set J} :
    Selects (observe q b) (valid law s) ↔
      ∀ x, (∀ y, observe q b x = observe q b y → y ∉ solv law s) ∨
        (∃ k, k ≤ s ∧ ∃ a, ∀ y, observe q b x = observe q b y → law k y a) := by
  rw [selects_iff_common]
  exact forall_congr' fun x => common_iff law s {y | observe q b x = observe q b y}

/-- Theorem 21.32. Preserve every single correct history rule. The
actual sequence of queries and answers is unchanged at each input. -/
theorem correct_of_solv_eq (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a)
    (e : solv law s = solv law' t) {r : Rule A (Output V)}
    (hc : Correct q (valid law s) r) : Correct q (valid law' t) r :=
  hc.mono ((preserve_iff st keep).mpr e)

/-- Theorem 21.32. A decoder on any selected observation image remains valid. -/
theorem selects_of_solv_eq (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a)
    (e : solv law s = solv law' t) {b : Set J}
    (hs : Selects (observe q b) (valid law s)) :
    Selects (observe q b) (valid law' t) :=
  selects_mono_valid hs ((preserve_iff st keep).mpr e)

/-- Theorem 21.32. Both optima are nonincreasing, including infinite
values for infeasible observation problems. -/
theorem costs_of_solv_eq (q : ∀ j, U → A j) (c : J → ℝ≥0) (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a)
    (e : solv law s = solv law' t) :
    staticCost q (valid law' t) c ≤ staticCost q (valid law s) c ∧
      adaptiveCost q (valid law' t) c ≤ adaptiveCost q (valid law s) c :=
  ⟨staticCost_mono q c ((preserve_iff st keep).mpr e),
    adaptiveCost_mono q c ((preserve_iff st keep).mpr e)⟩

/-- Theorem 21.32. In the all-solvable case every correct procedure
persists and neither optimal cost increases. -/
theorem preserve_of_all (q : ∀ j, U → A j) (c : J → ℝ≥0) (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a)
    (all : ∀ x, x ∈ solv law s) :
    (∀ r, Correct q (valid law s) r → Correct q (valid law' t) r) ∧
      staticCost q (valid law' t) c ≤ staticCost q (valid law s) c ∧
      adaptiveCost q (valid law' t) c ≤ adaptiveCost q (valid law s) c :=
  ⟨fun _ => correct_of_solv_eq st keep (solv_eq_of_all st keep all),
    costs_of_solv_eq q c st keep (solv_eq_of_all st keep all)⟩

end Enlarging

/-- §21.14. When the chosen set is priced after observing, specify the
cost of a failure answer as well as the cost of each actual set. -/
def outputPrice (w : E → ℝ≥0) (failure : ℝ≥0) : Output V → ℝ≥0
  | none => failure
  | some r => w r.fst

/-- The actual terminating executions used to charge a selected output.
Keeping the label and query list together avoids combining costs from
different inputs. -/
abbrev Execution (q : ∀ j, U → A j) (r : Rule A (Output V)) :=
  {e : U × List J × Output V // Runs q r e.1 [] e.2.1 e.2.2}

/-- §21.14, final cost convention. Optimize the joint cost of the
questions and returned answer on each actual input. -/
noncomputable def worstWithOutput (q : ∀ j, U → A j) (r : Rule A (Output V))
    (c : J → ℝ≥0) (charge : Output V → ℝ≥0) : ℝ≥0∞ :=
  ⨆ e : Execution q r, (charge e.val.2.2 : ℝ≥0∞) + runCost c e.val.2.1

variable {r : Rule A (Output V)}

/-- API for an output-dependent bound. Each realized answer incurs
its own charge in addition to all actual questions. -/
theorem output_charge_le (c : J → ℝ≥0) (charge : Output V → ℝ≥0)
    {x : U} {js : List J} {z : Output V} (run : Runs q r x [] js z) :
    (charge z : ℝ≥0∞) + runCost c js ≤ worstWithOutput q r c charge :=
  le_iSup (fun e : Execution q r => (charge e.val.2.2 : ℝ≥0∞) + runCost c e.val.2.1)
    ⟨(x, js, z), run⟩

/-- API comparing the joint execution index with the cost in Setting 21.19. -/
theorem worstCost_eq_executions (q : ∀ j, U → A j) (r : Rule A (Output V)) (c : J → ℝ≥0) :
    worstCost q r c = ⨆ e : Execution q r, runCost c e.val.2.1 := by
  apply le_antisymm
  · exact worstCost_le_iff.mpr fun x js z h =>
      le_iSup (fun e : Execution q r => runCost c e.val.2.1) ⟨(x, js, z), h⟩
  · exact iSup_le fun e => e.property.runCost_le_worstCost c

/-- §21.14. On nonempty input, a fixed amount for every valid output
separates as the same amount plus the ordinary worst observation cost. -/
theorem worstWithOutput_fixed [Nonempty U] {ok : U → Output V → Prop}
    (hc : Correct q ok r) (c : J → ℝ≥0) {charge : Output V → ℝ≥0} {d : ℝ≥0}
    (fixed : ∀ x z, ok x z → charge z = d) :
    worstWithOutput q r c charge = (d : ℝ≥0∞) + worstCost q r c := by
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨js, z, run, _⟩ := hc x
  haveI : Nonempty (Execution q r) := ⟨⟨(x, js, z), run⟩⟩
  rw [worstWithOutput, worstCost_eq_executions, ENNReal.add_iSup]
  apply iSup_congr
  intro e
  rw [fixed _ _ (hc.valid_of_runs e.property)]

/-- §21.14. If the set is prescribed before any reply, it can be
priced as a scope. Its fixed price also applies on a failure input. -/
theorem worstWithOutput_prescribed [Nonempty U] {ok : U → Output V → Prop}
    (hc : Correct q ok r) (c : J → ℝ≥0) (w : E → ℝ≥0) (k : E)
    (prescribed : ∀ x p, ok x (some p) → p.fst = k) :
    worstWithOutput q r c (outputPrice w (w k)) = (w k : ℝ≥0∞) + worstCost q r c := by
  apply worstWithOutput_fixed hc
  intro x z hz
  cases z with
  | none => rfl
  | some p => exact congrArg w (prescribed x p hz)

/-- §21.14. On empty input there is no returned output to charge. -/
theorem worstWithOutput_empty [IsEmpty U] (q : ∀ j, U → A j) (r : Rule A (Output V))
    (c : J → ℝ≥0) (charge : Output V → ℝ≥0) : worstWithOutput q r c charge = 0 :=
  bot_unique (iSup_le fun e => isEmptyElim e.val.1)

end SHIGURE.Overwrite.Choice
