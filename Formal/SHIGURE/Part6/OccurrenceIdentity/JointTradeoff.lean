import Mathlib.SetTheory.Cardinal.Basic
import Formal.SHIGURE.Part6.OccurrenceIdentity.ProductReadings

/-! # Separate minima need not be jointly attainable (Theorem 17.11)

## Implementation notes

The two occurrences of each sort have a common initial reading. A single binary
relation couples the sorts through the positive row (0,0) and the negative row
(1,1). Recording the full complement of the positive row would also forbid each
individual collapse. We keep the attribute types dependent on the sort so the
two cardinalities measure actual codomains, including for the one-valued map.
-/

namespace SHIGURE.Occurrence.JointTradeoff

open Cardinal

/-- The two sorts in the example for Theorem 17.11 each supply one coordinate. -/
abbrev signature : Signature where
  SortType := Bool
  Total := Empty
  Partial := Empty
  Rel := Unit
  Quantity := Empty
  totalArity := Empty.elim
  partialArity := Empty.elim
  relInputs := fun _ => [false, true]
  quantityArity := Empty.elim

/-- The opposite diagonal entries are the only records in the example. -/
def records : System (σ := signature) (fun _ => Bool) where
  fixed := ∅
  request := fun _ _ _ => False
  rows sign
    | .relation _ => { .cons (!sign) (.cons (!sign) .empty) }
    | .domain p | .graph (.partialOp p) => nomatch p
    | .graph (.total t) => nomatch t
    | .graph (.quantity q) => nomatch q
  output_domain := fun p => nomatch p

/-- No subsets or readings are designated, isolating the signed record test. -/
def vocabulary : Vocabulary (σ := signature) (fun _ => Bool) where
  subsets := fun _ => ∅
  uses := fun _ => ∅

/-- Both sorts use the constant initial reading of Setting 17.9. -/
def initial (_ _ : Bool) : Unit := ()

/-- For the records above, soundness in Setting 17.9 is exactly separation
of the two entries by at least one attribute. -/
theorem soundProduct_iff {U : Bool → Type*} (a : ∀ s, Bool → U s) :
    vocabulary.SoundProduct records initial a ↔
      a false false ≠ a false true ∨ a true false ≠ a true true := by
  rw [Vocabulary.soundProduct_iff, Vocabulary.Sound, records.separated_iff_compatible,
    ← not_and_or]
  constructor
  · rintro h ⟨h₀, h₁⟩
    apply h.1.2.2.2 (.relation ()) (.cons false (.cons false .empty))
      (.cons true (.cons true .empty)) rfl rfl
    intro s i
    cases i with
    | here => exact (joint_iff _ _ _ _).mpr ⟨rfl, h₀⟩
    | there j =>
      cases j with
      | here => exact (joint_iff _ _ _ _).mpr ⟨rfl, h₁⟩
      | there k => nomatch k
  · intro h
    refine ⟨⟨fun _ _ _ hr => False.elim hr, ?_, fun _ hf => False.elim hf, ?_⟩,
      fun _ _ hQ => False.elim hQ, fun _ _ hc => False.elim hc⟩
    · intro e
      cases e with
      | total t => nomatch t
      | partialOp p => nomatch p
      | quantity q => nomatch q
    · intro t x y hx hy hxy
      cases t with
      | domain p => nomatch p
      | graph e =>
        cases e with
        | total t => nomatch t
        | partialOp p => nomatch p
        | quantity q => nomatch q
      | relation r =>
        obtain rfl : x = .cons false (.cons false .empty) := hx
        obtain rfl : y = .cons true (.cons true .empty) := hy
        exact h ⟨((joint_iff _ _ _ _).mp (hxy .here)).2,
          ((joint_iff _ _ _ _).mp (hxy (.there .here))).2⟩

/-- Theorem 17.11, both cardinality pairs (1,2) and (2,1) occur for the same
system. The uncollapsed coordinate retains its occurrence as the attribute. -/
theorem exists_soundProduct_one_two (s : Bool) :
    ∃ (U : Bool → Type) (a : ∀ t, Bool → U t),
      vocabulary.SoundProduct records initial a ∧ #(U s) = 1 ∧ #(U (!s)) = 2 := by
  let U (t : Bool) : Type := if t = s then Unit else Bool
  let a (t x : Bool) : U t := by
    unfold U
    split
    · exact ()
    · exact x
  refine ⟨U, a, (soundProduct_iff a).mpr ?_, ?_, ?_⟩
  · cases s
    · exact Or.inr Bool.false_ne_true
    · exact Or.inl Bool.false_ne_true
  · simp only [U, if_pos rfl, mk_unit]
  · cases s <;> exact mk_bool

/-- Theorem 17.11, each sort separately has minimum cardinality one.
An attribute on the occurrence `false` always supplies a value. -/
theorem individual_minimum (s : Bool) :
    IsLeast {κ : Cardinal.{0} | ∃ (U : Bool → Type) (a : ∀ t, Bool → U t),
      vocabulary.SoundProduct records initial a ∧ #(U s) = κ} 1 := by
  constructor
  · obtain ⟨U, a, h, hs, _⟩ := exists_soundProduct_one_two s
    exact ⟨U, a, h, hs⟩
  · rintro _ ⟨U, a, _, rfl⟩
    exact one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨a s false⟩)

/-- Theorem 17.11, no family attaining both individual minima is sound,
even allowing arbitrary attribute types of cardinality at most one. -/
theorem not_joint_minimum {U : Bool → Type*} (a : ∀ s, Bool → U s)
    (h₀ : #(U false) ≤ 1) (h₁ : #(U true) ≤ 1) :
    ¬ vocabulary.SoundProduct records initial a := by
  intro h
  rcases (soundProduct_iff a).mp h with h | h
  · exact h ((le_one_iff_subsingleton.mp h₀).elim _ _)
  · exact h ((le_one_iff_subsingleton.mp h₁).elim _ _)

end SHIGURE.Occurrence.JointTradeoff
