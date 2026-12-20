import Formal.SHIGURE.Part6.RepairObservation.Selected.Queries
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Count
import Mathlib.Data.Fintype.Option

/-! # Static necessity of all named positions

## Implementation notes

The mixed table of Proposition 21.16 can place its selected zero at
any index, so requiring a correct static decoder forces every bit as
well as the selector. The explicit schedule reads all positions in
their given order and looks up a bit in the resulting history.
-/

namespace SHIGURE.Query.Selected

open Decision

variable {m : ℕ}

/-- Proposition 21.16. Reading every primitive query recovers the input. -/
theorem observe_injective (m : ℕ) :
    Function.Injective (observe (read (m := m)) Set.univ) := by
  intro x y h
  have e := observe_eq_iff.mp h
  exact Prod.ext (e none (Set.mem_univ _)) (funext fun i => e (some i) (Set.mem_univ _))

/-- Proposition 21.16. The entire question set suffices, and omitting
any single query makes the static observation insufficient. -/
theorem selects_iff_all (hm : 2 ≤ m) {t : Set (Question m)} :
    Selects (observe read t) valid ↔ t = Set.univ := by
  rw [selects_iff_common]
  constructor
  · intro h
    have both (i : Fin m) : none ∈ t ∧ some i ∈ t := by
      obtain ⟨_, same⟩ := h (base i)
      exact forced_pair hm i same
    apply Set.eq_univ_of_forall
    rintro (_ | i)
    · exact (both ⟨1, hm⟩).1
    · exact (both i).2
  · rintro rfl x
    refine ⟨decide (x.2 x.1 = 0), ?_⟩
    intro y e
    rw [← observe_injective m e]
    exact valid_decide x

/-- The same criterion for a finite selection under the count or cost objective. -/
theorem selects_finset_iff (hm : 2 ≤ m) {t : Finset (Question m)} :
    Selects (observe read (t : Set (Question m))) valid ↔ t = Finset.univ := by
  rw [selects_iff_all hm, ← Finset.coe_univ, Finset.coe_inj]

/-- Proposition 21.16. A fixed schedule asking the selector and all bits once. -/
def schedule (m : ℕ) : List (Question m) :=
  none :: (List.finRange m).map some

/-- Read a bit from a record after all the static queries have finished. -/
def testBit : Sigma (Reply (m := m)) → Option Bool
  | ⟨none, _⟩ => none
  | ⟨some _, b⟩ => some (zeroTest b)

/-- The static decoder uses the earliest reply to select one later answer. -/
def finish (h : History (Reply (m := m))) : Option Bool :=
  match h.reverse with
  | ⟨none, i⟩ :: bits => (bits[(i : Fin m).val]?).bind testBit
  | _ => none

/-- The actual decoder extracts exactly the bit requested by the selector. -/
theorem finish_record (x : Input m) :
    finish (record read x (schedule m)) = some (decide (x.2 x.1 = 0)) := by
  simp [finish, record, schedule, read, testBit, zeroTest]
  rfl

/-- The static procedure is correct in the full history semantics. -/
theorem correct_schedule (m : ℕ) :
    Correct read valid (plan (schedule m) finish) :=
  correct_plan fun x => ⟨_, finish_record x, valid_decide x⟩

/-- Proposition 21.16. The static procedure uses exactly one more query
than the number of bits on every input. -/
theorem schedule_length (m : ℕ) : (schedule m).length = m + 1 := by
  simp [schedule]

/-- The complete query index set contains the same number of entries. -/
theorem card_questions (m : ℕ) :
    (Finset.univ : Finset (Question m)).card = m + 1 := by
  simp [Question]

/-- Proposition 21.16. The exact static optimum. -/
theorem static_eq (hm : 2 ≤ m) : staticCount (read (m := m)) valid = ↑(m + 1) := by
  rw [← card_questions m]
  refine le_antisymm (minCount_le ((selects_finset_iff hm).mpr rfl)) (le_minCount ?_)
  intro t ht
  rw [(selects_finset_iff hm).mp ht]

end SHIGURE.Query.Selected
