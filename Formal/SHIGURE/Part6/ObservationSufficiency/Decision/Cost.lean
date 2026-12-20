import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Execution
import Mathlib.Data.Finset.Defs
import Mathlib.Order.CompleteLattice.Basic

/-! # Worst costs for adaptive and static querying

## Implementation notes

One complete-lattice argument serves query counts (Theorem 20.7) and
nonnegative weights (§21.10). An execution cost is a function of a list.
Its supremum runs over all inputs and all terminating runs. Correctness
is imposed separately in the infimum, so divergence cannot lower a
procedure's cost in the optimization. The bottom element is the empty
supremum and the top element is the empty infimum.
-/

namespace SHIGURE.Query.Decision

universe u v w z c
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}
variable {C : Type c} [CompleteLattice C]

/-- §21.10. Supremum over the actual runs of the deterministic procedure,
with every occurrence of a question retained in the cost input. -/
noncomputable def worst (q : ∀ j : J, U → A j) (r : Rule A Z) (charge : List J → C) : C :=
  ⨆ (x : U) (js : List J) (z : Z) (_ : Runs q r x [] js z), charge js

/-- §§20.4, 21.4, 21.10. Optimize the worst cost over all correct rules. -/
noncomputable def adaptive (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (charge : List J → C) : C :=
  ⨅ r : {r // Correct q valid r}, worst q r.val charge

/-- §21.4. Static optimization for a specified admissibility test on
finite sets, including the case where none is admissible. -/
noncomputable def minValue (price : Finset J → C) (P : Finset J → Prop) : C :=
  ⨅ s : {s // P s}, price s.val

variable {q : ∀ j : J, U → A j} {r : Rule A Z} {valid valid' : U → Z → Prop}
variable {charge : List J → C} {price : Finset J → C} {P Q : Finset J → Prop} {b : C}

/-- API lower bound on worst cost from a single particular run. -/
theorem Runs.le_worst {x : U} {js : List J} {z : Z} (e : Runs q r x [] js z)
    (charge : List J → C) : charge js ≤ worst q r charge :=
  le_iSup₂_of_le x js (le_iSup₂_of_le z e le_rfl)

/-- API for proving worst-cost bounds directly from runs. -/
theorem worst_le_iff :
    worst q r charge ≤ b ↔ ∀ x js z, Runs q r x [] js z → charge js ≤ b :=
  ⟨fun h _ _ _ e => (e.le_worst charge).trans h,
    fun h => iSup_le fun x => iSup_le fun js => iSup_le fun z => iSup_le (h x js z)⟩

/-- §21.10. No input means no run to charge. -/
theorem worst_of_isEmpty [IsEmpty U] (q : ∀ j : J, U → A j) (r : Rule A Z)
    (charge : List J → C) : worst q r charge = ⊥ :=
  bot_unique (worst_le_iff.mpr fun x => isEmptyElim x)

/-- API for the lower bound against all correct adaptive rules. -/
theorem le_adaptive (h : ∀ r, Correct q valid r → b ≤ worst q r charge) :
    b ≤ adaptive q valid charge :=
  le_iInf fun r => h r.val r.property

/-- API for the upper bound supplied by any correct adaptive rule. -/
theorem Correct.adaptive_le (hc : Correct q valid r) (charge : List J → C) :
    adaptive q valid charge ≤ worst q r charge :=
  iInf_le (fun a : {a // Correct q valid a} => worst q a.val charge) ⟨r, hc⟩

/-- API for an upper bound from one valid run per input. Determinism
makes these bounds apply to every run of the same rule. -/
theorem adaptive_le_of_runs (r : Rule A Z) (h : ∀ x, ∃ js z,
    Runs q r x [] js z ∧ valid x z ∧ charge js ≤ b) : adaptive q valid charge ≤ b := by
  have hc : Correct q valid r := by
    intro x
    obtain ⟨js, z, e, hz, _⟩ := h x
    exact ⟨js, z, e, hz⟩
  refine (hc.adaptive_le charge).trans (worst_le_iff.mpr ?_)
  intro x js z e
  obtain ⟨ks, t, e', _, hb⟩ := h x
  rw [(e.unique e').1]
  exact hb

/-- §21.4. A single output valid for all inputs is attainable without queries. -/
theorem adaptive_le_nil (q : ∀ j : J, U → A j) (charge : List J → C) (z : Z)
    (h : ∀ x, valid x z) : adaptive q valid charge ≤ charge [] :=
  adaptive_le_of_runs (fun _ => some (.inr z))
    (fun x => ⟨[], z, .stop rfl, h x, le_rfl⟩)

/-- §21.10. Even if the output type is empty, the empty problem has
optimal cost zero in a cost lattice with zero as bottom. -/
theorem adaptive_of_isEmpty [IsEmpty U] (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (charge : List J → C) : adaptive q valid charge = ⊥ :=
  bot_unique (adaptive_le_of_runs (fun _ => none) fun x => isEmptyElim x)

/-- §21.14. Enlarging the validity relation can only lower the adaptive optimum. -/
theorem adaptive_mono (q : ∀ j : J, U → A j) (charge : List J → C)
    (h : ∀ x z, valid x z → valid' x z) :
    adaptive q valid' charge ≤ adaptive q valid charge :=
  le_adaptive fun _ hc => (hc.mono h).adaptive_le charge

/-- API for the top value in the absence of a correct procedure. -/
theorem adaptive_eq_top_of_no_correct (h : ¬ ∃ r, Correct q valid r)
    (charge : List J → C) : adaptive q valid charge = ⊤ :=
  top_unique (le_adaptive fun r hc => (h ⟨r, hc⟩).elim)

/-- API lower bound for all admissible finite sets. -/
theorem le_minValue (h : ∀ s, P s → b ≤ price s) : b ≤ minValue price P :=
  le_iInf fun s => h s.val s.property

/-- API upper bound from a specified finite set. -/
theorem minValue_le (price : Finset J → C) {s : Finset J} (hs : P s) :
    minValue price P ≤ price s :=
  iInf_le (fun a : {s // P s} => price a.val) ⟨s, hs⟩

/-- §21.14. Enlarging the class of admissible static choices only lowers cost. -/
theorem minValue_mono (price : Finset J → C) (h : ∀ s, P s → Q s) :
    minValue price Q ≤ minValue price P :=
  le_minValue fun s hs => minValue_le price (h s hs)

/-- §§20.4, 21.10. When every individual price is finite, top means
that no admissible finite set exists. -/
theorem minValue_eq_top_iff (finite : ∀ s, price s ≠ ⊤) :
    minValue price P = ⊤ ↔ ¬ ∃ s, P s := by
  refine ⟨?_, fun h => top_unique (le_minValue fun s hs => (h ⟨s, hs⟩).elim)⟩
  rintro e ⟨s, hs⟩
  exact finite s (top_unique (e ▸ minValue_le price hs))

end SHIGURE.Query.Decision
