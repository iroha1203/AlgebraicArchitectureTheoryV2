import Formal.SHIGURE.Part7.ChangePathsCosts.TreeTerms
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTables

/-! # Connecting the finite searches of Theorem 23.2 to Theorem E.6

## Implementation notes

An exhaustive traversal can repeat candidates and does not require equality on the
semantic objects. The finite variable here is a position in that traversal. The
one-bag instance tests the original primitive failures and charges the original
fee at each position. It returns all minimizing positions. Reading the traversal
at these positions preserves witnesses and works also for an empty traversal.
This instance applies in particular to the zero-cost comparison search of E.6.
-/

namespace SHIGURE.TreeOptimization

open SHIGURE.Observation SHIGURE.FiniteDetermination.Search

universe u

variable {A : Type u} {P : A → Prop} (e : Enumeration A) (s : Scan P) (c : A → ℚ≥0)

/-- A finite name for a candidate, even when two names denote the same candidate. -/
abbrev Index := Fin e.values.length

/-- Completeness of the original traversal yields a position of every candidate. -/
theorem index_surjective : Function.Surjective e.values.get :=
  fun a => List.mem_iff_get.mp (e.complete a)

/-- Place the given tests and cost on the single variable carrying a position. -/
def scanTerm (_ : Unit) : Term (fun _ : Unit => Index e) where
  support := Finset.univ
  test x := decide (s.failures (e.values.get (x ⟨(), Finset.mem_univ _⟩)) = [])
  fee x := c (e.values.get (x ⟨(), Finset.mem_univ _⟩))

/-- The original checks are recovered from the table on positions. -/
theorem mem_scanTerm_iff (x : Unit → Index e) :
    x ∈ admissible (scanTerm e s c) ↔ P (e.values.get (x ())) := by
  rw [mem_admissible_iff]
  simp [scanTerm, onSet_apply, s.correct]

/-- The term reads the original cost at that position exactly once. -/
theorem scanTerm_charge (x : Unit → Index e) :
    charge (scanTerm e s c) x = c (e.values.get (x ())) := by
  simp [charge_eq_sum, scanTerm, onSet_apply]

/-- Optimize a finite primitive search without requiring equality on whole candidates.
The returned list traverses the winning positions in input order. -/
def solveScan : Value × List A :=
  let out := oneBag (scanTerm e s c)
  let keep := (List.finRange e.values.length).filter fun i =>
    decide ((fun _ : Unit => i) ∈ out.2)
  (out.1, keep.map e.values.get)

/-- The one-bag computation saves exactly the positions of legal candidates attaining
the computed value. -/
theorem mem_scan_positions_iff (x : Unit → Index e) :
    x ∈ (oneBag (scanTerm e s c)).2 ↔
      P (e.values.get (x ())) ∧ (c (e.values.get (x ())) : Value) = (solveScan e s c).1 := by
  rw [mem_oneBag_iff_value, mem_scanTerm_iff, scanTerm_charge]
  rfl

/-- Every legal candidate bounds the resulting value from above. -/
theorem solveScan_le (a : A) (ha : P a) :
    (solveScan e s c).1 ≤ (c a : Value) := by
  obtain ⟨i, rfl⟩ := index_surjective e a
  change (oneBag (scanTerm e s c)).1 ≤ _
  rw [oneBag_value]
  have hi := (mem_scanTerm_iff e s c (fun _ => i)).mpr ha
  exact Finset.inf_le_of_le hi (congrArg (fun q : ℚ≥0 => (q : Value))
    (scanTerm_charge e s c (fun _ => i))).le

/-- The solver's list contains exactly the legal candidates of the computed cost. -/
theorem mem_solveScan_iff (a : A) :
    a ∈ (solveScan e s c).2 ↔ P a ∧ (c a : Value) = (solveScan e s c).1 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact (mem_scan_positions_iff e s c (fun _ => i)).mp
      (of_decide_eq_true (List.mem_filter.mp hi).2)
  · intro h
    obtain ⟨i, rfl⟩ := index_surjective e a
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i,
      decide_eq_true ((mem_scan_positions_iff e s c (fun _ => i)).mpr h)⟩, rfl⟩

/-- The output list is nonempty exactly at finite values. -/
theorem solveScan_nonempty_iff :
    (∃ a, a ∈ (solveScan e s c).2) ↔ (solveScan e s c).1 ≠ ⊤ := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← ((mem_solveScan_iff e s c a).mp ha).2]
    exact WithTop.coe_ne_top
  · intro h
    have hn : (oneBag (scanTerm e s c)).2.Nonempty :=
      (oneBag_nonempty_iff (scanTerm e s c)).mpr h
    obtain ⟨x, hx⟩ := hn
    exact ⟨_, (mem_solveScan_iff e s c _).mpr ((mem_scan_positions_iff e s c x).mp hx)⟩

/-- Theorem E.6 gives infinity exactly when the original primitive constraints have no solution. -/
theorem solveScan_eq_top_iff : (solveScan e s c).1 = ⊤ ↔ ¬ ∃ a, P a := by
  constructor
  · rintro h ⟨a, ha⟩
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (solveScan_le e s c a ha) h
  · intro h
    by_contra hn
    obtain ⟨a, ha⟩ := (solveScan_nonempty_iff e s c).mpr hn
    exact h ⟨a, ((mem_solveScan_iff e s c a).mp ha).1⟩

/-- A certificate from the failed search of Theorem 23.2 detects exactly the empty
minimum, and each such failure admits this replayable certificate. -/
theorem solveScan_eq_top_iff_replay :
    (solveScan e s c).1 = ⊤ ↔ s.replay e (s.log e) = true :=
  (solveScan_eq_top_iff e s c).trans (s.replay_log e).symm

/-- Exact characterization by the original tests and costs, independent of the encoding. -/
theorem mem_solveScan_iff_minimal (a : A) :
    a ∈ (solveScan e s c).2 ↔ P a ∧ ∀ b, P b → c a ≤ c b := by
  rw [mem_solveScan_iff]
  refine and_congr_right fun ha => ?_
  constructor
  · intro he b hb
    exact WithTop.coe_le_coe.mp (he.le.trans (solveScan_le e s c b hb))
  · intro h
    have hn := ne_top_of_le_ne_top WithTop.coe_ne_top (solveScan_le e s c a ha)
    obtain ⟨b, hb⟩ := (solveScan_nonempty_iff e s c).mpr hn
    obtain ⟨hp, he⟩ := (mem_solveScan_iff e s c b).mp hb
    exact le_antisymm ((WithTop.coe_le_coe.mpr (h b hp)).trans he.le) (solveScan_le e s c a ha)

/-- Retain the semantic and optimality proofs with every returned candidate. -/
def optimalScan : Enumeration {a // P a ∧ ∀ b, P b → c a ≤ c b} :=
  let rows := (solveScan e s c).2
  have valid : ∀ a ∈ rows, P a ∧ ∀ b, P b → c a ≤ c b :=
    fun a => (mem_solveScan_iff_minimal e s c a).mp
  ⟨rows.attachWith _ valid, fun a => (List.mem_attachWith valid a).mpr
    ((mem_solveScan_iff_minimal e s c a.val).mpr a.property)⟩

/-- In particular, when every fee is zero no passing comparison candidate is dropped. -/
theorem mem_zeroScan_iff (a : A) :
    a ∈ (solveScan e s (fun _ => 0)).2 ↔ P a := by
  rw [mem_solveScan_iff_minimal]
  simp

/-- The zero-cost min-plus computation returns a traversal with the original witnesses.
The semantic inputs and outputs agree with the search of Theorem 23.2. -/
def zeroScan : Enumeration {a // P a} :=
  let rows := (solveScan e s (fun _ => 0)).2
  have valid : ∀ a ∈ rows, P a := fun a => (mem_zeroScan_iff e s a).mp
  ⟨rows.attachWith _ valid, fun a => (List.mem_attachWith valid a).mpr
    ((mem_zeroScan_iff e s a.val).mpr a.property)⟩

end SHIGURE.TreeOptimization
