import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Correction

/-! # Classifying input tables before searching query sets

## Implementation notes

Proposition 21.9(5) treats empty input and entirely insoluble input
before starting the search over observations. Both cases are exposed
to callers. A third case carries a soluble point as used in Theorem 21.6.
All three cases can be recognized from the same finite tables.
-/

namespace SHIGURE.Query.Enumeration

variable {R V H Y U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] [DecidableEq Y]
  (E : Correction R V H Y) (input : U → V)

/-- The three possibilities for the known input fiber. -/
inductive Status (U : Type*) where
  /-- There are no realizable inputs. -/
  | empty
  /-- There is a realizable input, but none admits a correction. -/
  | insoluble
  /-- A realizable input with a correction was found. -/
  | base (x : U)

/-- Proposition 21.9(5). Check for an empty table, then try finding
a soluble input by enumerating correction vectors. -/
def classify (us : List U) (hs : List H) : Status U :=
  if us.isEmpty then .empty
  else match us.find? (fun x => (correction E hs (input x)).isSome) with
    | none => .insoluble
    | some x => .base x

variable {us : List U} {hs : List H} (rows : ∀ x, x ∈ us) (cover : ∀ h, h ∈ hs)

/-- The classifier reports emptiness exactly on the empty input family. -/
theorem classify_empty_iff (rows : ∀ x, x ∈ us) (hs : List H) :
    classify E input us hs = .empty ↔ IsEmpty U := by
  have empty : us = [] ↔ IsEmpty U := by
    rw [List.eq_nil_iff_forall_not_mem]
    exact ⟨fun h => ⟨fun x => h x (rows x)⟩, fun h x => (h.false x).elim⟩
  rw [← empty, classify]
  split
  · exact iff_of_true rfl (List.isEmpty_iff.mp ‹_›)
  · rename_i h
    have ne := mt List.isEmpty_iff.mpr h
    split <;> simp [ne]

include rows cover in
/-- The second branch has an input, but no input has a correction. -/
theorem classify_insoluble_iff :
    classify E input us hs = .insoluble ↔
      Nonempty U ∧ ∀ x, ¬ E.Solvable (input x) := by
  have ne : us ≠ [] ↔ Nonempty U := by
    rw [Ne, List.eq_nil_iff_forall_not_mem, not_forall]
    simp only [not_not]
    exact ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, rows x⟩⟩
  have none : us.find? (fun x => (correction E hs (input x)).isSome) = none ↔
      ∀ x, ¬ E.Solvable (input x) := by
    rw [List.find?_eq_none]
    simp only [correction_isSome E cover]
    exact ⟨fun h x => h x (rows x), fun h x _ => h x⟩
  rw [← ne, ← none, classify]
  split
  · rename_i h
    simp [List.isEmpty_iff.mp h]
  · rename_i h
    have hn := mt List.isEmpty_iff.mpr h
    cases us.find? (fun x => (correction E hs (input x)).isSome) <;> simp [hn]

include cover in
/-- The base branch computes a specific soluble row. -/
theorem classify_base {x : U} (e : classify E input us hs = .base x) :
    E.Solvable (input x) := by
  unfold classify at e
  split at e
  · contradiction
  · split at e
    · contradiction
    · rename_i h
      cases e
      have yes := List.find?_some h
      exact (correction_isSome E cover _).mp yes

end SHIGURE.Query.Enumeration
