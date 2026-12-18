import Formal.SHIGURE.Part6.PartialPresentations.RecordFamily
import Formal.SHIGURE.Part6.PartialPresentations.EntryTest

/-! # Finite consistency tests with diagnostics (Theorem 18.3 (1))

## Implementation notes

We traverse ordered lists of worlds and labels with coverage proofs. This
allows repeated entries and avoids choosing an order on the active finset
after each deletion. A negative result retains one failed check per world.
Indexing each diagnostic by the world and active labels makes the report
independently usable without repeating the search or comparing whole worlds.
-/

namespace SHIGURE.Observation.Family

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v} (D : Family F ι)

/-- A failed check in Theorem 18.3 identifies the fixed background or an
active record, including a proof that this candidate violates it. -/
inductive TableViolation (s : Finset ι) (w : World F)
  | background (h : w ∉ D.background)
  | record (i : ι) (active : i ∈ s) (h : ¬ Entry.Matches w (D.entry i))

/-- The complete list of failed checks in Theorem 18.3. An empty list
certifies failure when the frame has no possible world. -/
@[ext] structure TableFailure (s : Finset ι) where
  /-- Each candidate is paired with its own diagnostic. -/
  rows : List ((w : World F) × D.TableViolation s w)
  /-- No candidate, including any slot assignment, was missed. -/
  complete : ∀ w, w ∈ rows.map Sigma.fst

variable {D} {s : Finset ι} {w : World F}

/-- Soundness of one diagnostic against Definition 18.1. -/
theorem TableViolation.not_mem (v : D.TableViolation s w) : w ∉ (D.select s).Comp := by
  intro hw
  obtain ⟨hb, he⟩ := (D.mem_select s w).mp hw
  cases v with
  | background h => exact h hb
  | record i hi h => exact h (he i hi)

/-- The exhaustive report excludes every completion of the selected records. -/
theorem TableFailure.not_nonempty (e : D.TableFailure s) : ¬ (D.select s).Comp.Nonempty := by
  rintro ⟨x, hx⟩
  obtain ⟨⟨y, v⟩, _, rfl⟩ := List.mem_map.mp (e.complete x)
  exact v.not_mem hx

variable (D) (s)

/-- Stop at the first completion or retain all diagnostics in input order.
Structural recursion gives termination even for an empty candidate list. -/
private def searchRows
    (inspect : ∀ w, ↥(D.select s).Comp ⊕ D.TableViolation s w) :
    (inputs : List (World F)) → ↥(D.select s).Comp ⊕
      { rows : List ((w : World F) × D.TableViolation s w) // rows.map Sigma.fst = inputs }
  | [] => .inr ⟨[], rfl⟩
  | x :: xs =>
    match inspect x with
    | .inl point => .inl point
    | .inr v =>
      match searchRows inspect xs with
      | .inl point => .inl point
      | .inr ⟨rows, h⟩ => .inr ⟨⟨x, v⟩ :: rows, congrArg (x :: ·) h⟩

variable [DecidableEq ι] [∀ t, DecidableEq (F.carrier t)]

/-- The background decision and carrier equality of Theorem 18.3 suffice
to exhibit either a completion or a specific reason to reject the world. -/
private def inspectWorld (labels : List ι) (covers : ∀ i, i ∈ labels)
    (bg : DecidablePred (· ∈ D.background)) (x : World F) :
    ↥(D.select s).Comp ⊕ D.TableViolation s x :=
  match bg x with
  | .isFalse h => .inr (.background h)
  | .isTrue hb =>
    match h : labels.find? (fun i =>
        decide (i ∈ s) && !@decide _ (Entry.decideMatches x (D.entry i))) with
    | some i =>
      have bad : i ∈ s ∧ ¬ Entry.Matches x (D.entry i) := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] using List.find?_some h
      .inr (.record i bad.1 bad.2)
    | none =>
      have ok : ∀ i ∈ s, Entry.Matches x (D.entry i) := by
        intro i hi
        simpa only [Bool.and_eq_true, decide_eq_true_eq, hi, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, not_not] using List.find?_eq_none.mp h i (covers i)
      .inl ⟨x, (D.mem_select s x).mpr ⟨hb, ok⟩⟩

/-- Theorem 18.3 (1). Given the exhaustive finite traversals and decidable
background, test every selection, including those reached by deleting records.
`Check.decision` reads the resulting nonemptiness decision. -/
def tableTest (inputs : List (World F)) (cover : ∀ x, x ∈ inputs)
    (labels : List ι) (covers : ∀ i, i ∈ labels) (bg : DecidablePred (· ∈ D.background)) :
    D.Test D.TableFailure := fun active =>
  match D.searchRows active (D.inspectWorld active labels covers bg) inputs with
  | .inl point => .found point
  | .inr ⟨rows, h⟩ =>
    let e : D.TableFailure active := ⟨rows, h.symm ▸ cover⟩
    .failed e e.not_nonempty

end SHIGURE.Observation.Family
