import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Cost
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Plan
import Mathlib.Algebra.Group.Units.Equiv

/-! # Reading replies in different coordinates on the same menu

## Implementation notes

Section 21.9. Convert each recorded answer at its own question type.
The original procedure sees all history entries, including repeated
questions. The comparison of individual rules only needs a map from
new answers to old answers. An equivalence, for example the shift
by a known offset, gives the reverse inequality for optima.
-/

namespace SHIGURE.Query.Decision

variable {U J Z : Type*} {A B : J → Type*} {C : Type*} [CompleteLattice C]
  {q : ∀ j : J, U → A j} {p : ∀ j : J, U → B j}
  (read : ∀ j, B j → A j)

/-- Apply the known coordinate change at each stored tag. -/
def readHistory (h : History B) : History A :=
  h.map fun a => ⟨a.1,read a.1 a.2⟩

/-- Reading a new entry keeps the original question tag. -/
theorem readHistory_cons (h : History B) (j : J) (b : B j) :
    readHistory read (⟨j,b⟩ :: h) = ⟨j,read j b⟩ :: readHistory read h := rfl

/-- A procedure for the new answers using only the known coordinate map. -/
def readRule (r : Rule A Z) : Rule B Z := r ∘ readHistory read

/-- The original rule decides the next instruction on the converted history. -/
theorem readRule_apply (r : Rule A Z) (h : History B) :
    readRule read r h = r (readHistory read h) := rfl

variable (same : ∀ j x, read j (p j x) = q j x)
include same

/-- Conversion of actual transcripts commutes with each ordered schedule. -/
theorem readHistory_record (x : U) (js : List J) :
    readHistory read (record p x js) = record q x js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [record_cons, record_cons]
    simp only [readHistory, List.map_append, List.map_cons, List.map_nil, same] at ih ⊢
    rw [ih]

/-- For any initial history, the new rule executes exactly when the
original rule executes on the converted history with the same output. -/
theorem runs_readRule_iff (r : Rule A Z) (x : U) (h : History B) (js : List J) (z : Z) :
    Runs p (readRule read r) x h js z ↔ Runs q r x (readHistory read h) js z := by
  induction js generalizing h with
  | nil => rw [runs_nil_iff, runs_nil_iff, readRule_apply]
  | cons j js ih => rw [runs_cons_iff, runs_cons_iff, ih, readRule_apply, readHistory_cons, same]

/-- The same output specification holds on the two sides. -/
theorem correct_readRule_iff (valid : U → Z → Prop) (r : Rule A Z) :
    Correct p valid (readRule read r) ↔ Correct q valid r := by
  simp only [Correct, runs_readRule_iff read same]
  rfl

/-- On each rule the entire list cost is unchanged. -/
theorem worst_readRule (r : Rule A Z) (charge : List J → C) :
    worst p (readRule read r) charge = worst q r charge := by
  apply le_antisymm
  · exact worst_le_iff.mpr fun x js z run =>
      ((runs_readRule_iff read same r x [] js z).mp run).le_worst charge
  · exact worst_le_iff.mpr fun x js z run =>
      ((runs_readRule_iff read same r x [] js z).mpr run).le_worst charge

/-- Reading old answers from new ones is enough to bound the optimum above. -/
theorem adaptive_le_of_readRule (valid : U → Z → Prop) (charge : List J → C) :
    adaptive p valid charge ≤ adaptive q valid charge :=
  le_adaptive fun r hc =>
    (((correct_readRule_iff read same valid r).mpr hc).adaptive_le charge).trans_eq
      (worst_readRule read same r charge)

omit same

/-- Inverse reply changes cancel even on histories that never occur. -/
theorem readRule_symm (e : ∀ j, B j ≃ A j) (r : Rule A Z) :
    readRule (fun j => (e j).symm) (readRule (fun j => e j) r) = r := by
  funext h
  rw [readRule_apply, readRule_apply]
  congr 1
  induction h with
  | nil => rfl
  | cons a h ih =>
    obtain ⟨j,b⟩ := a
    rw [readHistory_cons, readHistory_cons, Equiv.apply_symm_apply, ih]

/-- A reversible change of answers preserves the optimum for any list cost. -/
theorem adaptive_eq_of_readRule (e : ∀ j, B j ≃ A j)
    (eq : ∀ j x, e j (p j x) = q j x) (valid : U → Z → Prop) (charge : List J → C) :
    adaptive p valid charge = adaptive q valid charge :=
  le_antisymm (adaptive_le_of_readRule _ eq valid charge)
    (adaptive_le_of_readRule (fun j => (e j).symm)
      (fun j x => (e j).symm_apply_eq.mpr (eq j x).symm) valid charge)

/-- Known changes of origin are reversible for arbitrary additive groups. -/
theorem adaptive_eq_of_offset [∀ j, AddGroup (A j)] {shifted : ∀ j : J, U → A j}
    (c : ∀ j, A j) (diff : ∀ j x, shifted j x + c j = q j x)
    (valid : U → Z → Prop) (charge : List J → C) :
    adaptive shifted valid charge = adaptive q valid charge :=
  adaptive_eq_of_readRule (fun j => Equiv.addRight (c j)) diff valid charge

end SHIGURE.Query.Decision
