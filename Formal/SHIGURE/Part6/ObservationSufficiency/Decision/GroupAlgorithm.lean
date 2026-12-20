import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.GroupAction
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Search

/-! # The finite group-action algorithm

Theorem 20.7(3). The two lists are the rows and columns of the finite
action table. The hypotheses on them are coverage only. Duplicates are
harmless. The membership column is decidable and images can be compared.

## Implementation notes

We use a minimum scan of the enumerated subsets, saving the order of each
candidate for the generated rule. This avoids a noncomputable conversion
from an unordered finite set to a list. The failed scan of a single set
produces an incompatible element fixing the set. In particular a failed
search over all sets leads to a concrete witness from the full table.
-/

namespace SHIGURE.Query.Decision.Action

universe u v
variable {G : Type u} {X : Type v} [Group G] [MulAction G X] [DecidableEq X]
variable (Γ : Subgroup G) [DecidablePred (· ∈ Γ)]

/-- §20.4. Find a table row outside the subgroup fixing every selected point. -/
def obstruction (gs : List G) (s : Finset X) : Option G :=
  gs.find? fun g => decide (g ∉ Γ ∧ ∀ x ∈ s, g • x = x)

/-- §20.4. Check the stabilizer inclusion by searching for a violating row. -/
def passes (gs : List G) (s : Finset X) : Bool :=
  (obstruction Γ gs s).isNone

/-- §20.4. The table search returns the ordered points of a minimum set. -/
def minimum (gs : List G) (xs : List X) : Option (List X) :=
  cheapest xs (passes Γ gs) Finset.card

/-- §20.4. Is there a compatible row with exactly the recorded answers? -/
def classify (gs : List G) (js : List X) (h : History (fun _ : X => X)) : Bool :=
  gs.any fun g => decide (g ∈ Γ) && decide (record (imageAt G X) g js = h)

/-- §20.4. An executable procedure generated from the successful schedule. -/
def procedure (gs : List G) (js : List X) : Rule (fun _ : X => X) Bool :=
  plan js (fun h => some (classify Γ gs js h))

/-- Theorem 20.7(3). Return the negative witness or a schedule and its rule.
The default is unreachable on complete tables by `obstruction_of_no_minimum`. -/
def solve (gs : List G) (xs : List X) : G ⊕ (List X × Rule (fun _ : X => X) Bool) :=
  match minimum Γ gs xs with
  | some js => .inr (js, procedure Γ gs js)
  | none => .inl ((obstruction Γ gs xs.toFinset).getD 1)

variable {Γ} {gs : List G} {xs js : List X}

/-- §20.4. Every obstruction returned by the finite lookup has both
properties required of a negative witness. -/
theorem obstruction_some {s : Finset X} {g : G} (h : obstruction Γ gs s = some g) :
    g ∈ fixingSubgroup G (s : Set X) ∧ g ∉ Γ := by
  rw [obstruction] at h
  have witness := List.find?_some h
  have h' : g ∉ Γ ∧ ∀ x ∈ s, g • x = x := of_decide_eq_true witness
  exact ⟨(mem_fixingSubgroup_iff G).mpr h'.2, h'.1⟩

/-- §20.4. The checking procedure is sound and complete for each set. -/
theorem passes_iff (rows : ∀ g, g ∈ gs) (s : Finset X) :
    passes Γ gs s = true ↔ fixingSubgroup G (s : Set X) ≤ Γ := by
  rw [passes, Option.isNone_iff_eq_none, obstruction, List.find?_eq_none]
  simp only [decide_eq_true_eq]
  constructor
  · intro h g hg
    by_contra hn
    exact h g (rows g) ⟨hn, (mem_fixingSubgroup_iff G).mp hg⟩
  · exact fun h _ _ k => k.1 (h ((mem_fixingSubgroup_iff G).mpr k.2))

/-- §20.4. A successful search returns a duplicate-free minimum set, and
its length is already optimal among all correct adaptive procedures. -/
theorem minimum_some (rows : ∀ g, g ∈ gs) (cols : ∀ x, x ∈ xs)
    (h : minimum Γ gs xs = some js) :
    js.Nodup ∧ fixingSubgroup G (js.toFinset : Set X) ≤ Γ ∧
      (∀ s : Finset X, fixingSubgroup G (s : Set X) ≤ Γ → js.toFinset.card ≤ s.card) ∧
      (js.length : ℕ∞) = adaptiveCount (imageAt G X) (membership Γ) := by
  obtain ⟨hn, hs, hm⟩ := cheapest_spec cols (passes_iff (Γ := Γ) rows) h
  refine ⟨hn, hs, hm, ?_⟩
  rw [← List.toFinset_card_of_nodup hn, adaptiveCount_eq]
  exact le_antisymm (le_minCount fun s h => ENat.coe_le_coe.mpr (hm s h)) (minCount_le hs)

/-- §20.4. The set search fails exactly when there is no finite sufficient set. -/
theorem minimum_none_iff (rows : ∀ g, g ∈ gs) (cols : ∀ x, x ∈ xs) :
    minimum Γ gs xs = none ↔ ¬ ∃ s : Finset X, fixingSubgroup G (s : Set X) ≤ Γ :=
  cheapest_eq_none_iff cols (passes_iff rows) Finset.card

/-- §20.4. The finite table classifies every actual reply history correctly
as soon as the queried set passes the stabilizer test. -/
theorem classify_eq (rows : ∀ g, g ∈ gs)
    (hs : fixingSubgroup G (js.toFinset : Set X) ≤ Γ) (g : G) :
    classify Γ gs js (record (imageAt G X) g js) = decide (g ∈ Γ) := by
  apply (membership_iff_decide Γ g _).mp
  rw [membership, classify, List.any_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq, record_eq_iff]
  constructor
  · rintro ⟨k, _, hk, e⟩
    exact (mem_iff_of_observe_eq hs (g := k) (h := g)
      (observe_eq_iff.mpr fun j hj => e j (List.mem_toFinset.mp hj))).mp hk
  · exact fun hg => ⟨g, rows g, hg, fun _ _ => rfl⟩

/-- §20.4. The generated rule terminates after exactly the prescribed list. -/
theorem procedure_runs (rows : ∀ g, g ∈ gs)
    (hs : fixingSubgroup G (js.toFinset : Set X) ≤ Γ) (g : G) :
    Runs (imageAt G X) (procedure Γ gs js) g [] js (decide (g ∈ Γ)) :=
  runs_plan (congrArg some (classify_eq rows hs g))

/-- Theorem 20.7(3). The generated rule is correct on the entire group. -/
theorem procedure_correct (rows : ∀ g, g ∈ gs)
    (hs : fixingSubgroup G (js.toFinset : Set X) ≤ Γ) :
    Correct (imageAt G X) (membership Γ) (procedure Γ gs js) :=
  fun g => ⟨js, _, procedure_runs rows hs g, (membership_iff_decide Γ g _).mpr rfl⟩

/-- §20.4. A failed minimum search guarantees that the witness lookup
actually succeeds, because the full list of columns was also tested. -/
theorem obstruction_of_no_minimum (rows : ∀ g, g ∈ gs) (cols : ∀ x, x ∈ xs)
    (h : minimum Γ gs xs = none) :
    ∃ g, obstruction Γ gs xs.toFinset = some g := by
  cases e : obstruction Γ gs xs.toFinset with
  | some g => exact ⟨g, rfl⟩
  | none =>
    have hp : passes Γ gs xs.toFinset = true := by
      rw [passes, e]
      rfl
    exact ((minimum_none_iff rows cols).mp h
      ⟨_, (passes_iff rows xs.toFinset).mp hp⟩).elim

/-- Theorem 20.7(3), negative result. The returned row is indistinguishable
from the identity on every allowed query and lies outside the subgroup.
This rules out even pointwise terminating correct procedures. -/
theorem solve_negative (rows : ∀ g, g ∈ gs) (cols : ∀ x, x ∈ xs)
    {g : G} (e : solve Γ gs xs = .inl g) :
    g ∈ fixingSubgroup G (Set.univ : Set X) ∧ g ∉ Γ ∧
      (∀ x, imageAt G X x 1 = imageAt G X x g) ∧
      adaptiveCount (imageAt G X) (membership Γ) = ⊤ ∧
      ¬ ∃ r, Correct (imageAt G X) (membership Γ) r := by
  rw [solve] at e
  cases h : minimum Γ gs xs with
  | some js => rw [h] at e; cases e
  | none =>
    obtain ⟨k, hk⟩ := obstruction_of_no_minimum rows cols h
    rw [h, hk] at e
    have eq : k = g := Sum.inl.inj e
    subst g
    obtain ⟨hfix, hbad⟩ := obstruction_some hk
    have fix (x : X) : k • x = x :=
      (mem_fixingSubgroup_iff G).mp hfix x (List.mem_toFinset.mpr (cols x))
    exact ⟨(mem_fixingSubgroup_iff G).mpr (fun x _ => fix x), hbad,
      fun x => (one_smul G x).trans (fix x).symm,
      no_finite_set Γ X ((minimum_none_iff rows cols).mp h)⟩

/-- Theorem 20.7(3), positive result. The returned schedule is minimum
among all sufficient sets. Its generated rule is correct, attains the
adaptive optimum and can be evaluated with this exact query budget. -/
theorem solve_positive (rows : ∀ g, g ∈ gs) (cols : ∀ x, x ∈ xs)
    {r : Rule (fun _ : X => X) Bool} (e : solve Γ gs xs = .inr (js, r)) :
    js.Nodup ∧ fixingSubgroup G (js.toFinset : Set X) ≤ Γ ∧
      (∀ s : Finset X, fixingSubgroup G (s : Set X) ≤ Γ → js.toFinset.card ≤ s.card) ∧
      Correct (imageAt G X) (membership Γ) r ∧
      (js.length : ℕ∞) = adaptiveCount (imageAt G X) (membership Γ) ∧
      worstCount (imageAt G X) r = adaptiveCount (imageAt G X) (membership Γ) ∧
      ∀ g, execute r (fun x => g • x) [] js.length = some (decide (g ∈ Γ)) := by
  rw [solve] at e
  cases h : minimum Γ gs xs with
  | none => rw [h] at e; cases e
  | some l =>
    rw [h] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
    obtain ⟨hn, hs, hm, he⟩ := minimum_some rows cols h
    have hc := procedure_correct rows hs
    refine ⟨hn, hs, hm, hc, he, le_antisymm ?_ hc.adaptiveCount_le, ?_⟩
    · apply worstCount_le_iff.mpr
      intro g ks b run
      rw [(run.unique (procedure_runs rows hs g)).1]
      exact he.le
    · exact fun g => (procedure_runs rows hs g).execute_eq (Nat.le_refl _)

/-- Theorem 20.7(3), completeness. The positive branch occurs exactly
when there is a finite sufficient set in the sense of Theorem 20.4. -/
theorem solve_success_iff (rows : ∀ g, g ∈ gs) (cols : ∀ x, x ∈ xs) :
    (∃ p, solve Γ gs xs = .inr p) ↔
      ∃ s : Finset X, Sufficient (observe (imageAt G X) (s : Set X)) (fun g => g ∈ Γ) := by
  constructor
  · rintro ⟨⟨js, r⟩, e⟩
    exact ⟨js.toFinset, (sufficient_iff_fixing Γ _).mpr (solve_positive rows cols e).2.1⟩
  · rintro ⟨s, hs⟩
    rw [solve]
    cases h : minimum Γ gs xs with
    | some js => exact ⟨_, rfl⟩
    | none => exact ((minimum_none_iff rows cols).mp h
        ⟨s, (sufficient_iff_fixing Γ _).mp hs⟩).elim

end SHIGURE.Query.Decision.Action
