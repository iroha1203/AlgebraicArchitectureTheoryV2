import Formal.SHIGURE.Part6.OccurrenceIdentity.ProductReadings
import Formal.SHIGURE.Part6.OccurrenceIdentity.UnarySpecialization
import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextCongruence

/-! # Two values for evaluation, three for sound identification (Example 17.12)

## Implementation notes

Use the actual one-sort interpretation from Theorem 17.6. The observation
does not change along any transition, but the initial reading is different at
the two successors of a and b. The Boolean false stands for zero throughout.
-/

namespace SHIGURE.Occurrence.FourOccurrences

open QuotientsSymmetry

/-- The occurrences in the table of Example 17.12. -/
inductive Point where
  | a | b | c | d
  deriving DecidableEq

open Point

/-- Transition and observation columns of Example 17.12. -/
abbrev states : UnarySystem PUnit Bool where
  State := Point
  operation _ x := if x = b then c else x
  observe x := decide (x = d)

/-- Use the graph of T and optionally request the identification of a with b. -/
abbrev records (request : Bool) :=
  Unary.data states (fun x y => request = true ∧ x = a ∧ y = b)

/-- Initial reading p separates c from the other three occurrences. -/
def initial (_ : PUnit.{1}) (x : Point) := decide (x = c)

/-- Two values are enough to retain all iterated observations. -/
def two (_ : PUnit.{1}) (x : Point) := states.observe x

/-- The three-valued attribute of Example 17.12. -/
def three (_ : PUnit.{1}) : Point → Fin 3
  | a | c => 0
  | b => 1
  | d => 2

/-- The observation is constant on every forward orbit. -/
theorem invariant (n : ℕ) (x : Point) :
    states.observe ((states.operation PUnit.unit)^[n] x) = states.observe x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    cases x <;> rfl

/-- Example 17.12, membership in the singleton class of d distinguishes the two blocks. -/
theorem agreement_iff (r) (s : PUnit.{1}) (x y : Point) :
    ((records r).vocabulary.agreement s).r x y ↔ two s x = two s y := by
  cases s
  unfold records
  refine (Unary.agreement_iff_iterate states (fun x y => r = true ∧ x = a ∧ y = b) x y).trans ?_
  exact ⟨fun h => h 0, fun h n => (invariant n x).trans (h.trans (invariant n y).symm)⟩

/-- Even with the extra request the two values solve evaluation separation. -/
theorem separates (r) : (records r).vocabulary.Separates (records r).system initial two := by
  refine ⟨?_, fun s x y h => (agreement_iff r s x y).mpr ((joint_iff _ _ _ _).mp h).2⟩
  rintro s _ _ ⟨_, rfl, rfl⟩
  rfl

/-- A constant attribute cannot distinguish a from d. -/
theorem not_constant (r) :
    ¬ (records r).vocabulary.Separates (records r).system initial (fun _ _ => ()) := by
  intro h
  have bad := (agreement_iff r _ a d).mp (h.2 PUnit.unit rfl)
  exact Bool.false_ne_true bad

/-- The initial reading and the three-valued attribute jointly distinguish all four points. -/
theorem three_injective (s : PUnit.{1}) (x y : Point) :
    (joint (initial s) (three s)).r x y → x = y := by
  rw [joint_iff]
  cases s; cases x <;> cases y <;> decide

/-- The three-valued attribute attains sound identification with no requests. -/
theorem sound : (records false).vocabulary.SoundProduct (records false).system initial three := by
  apply ((records false).sound_iff _).mpr
  refine ⟨fun _ _ _ h => False.elim (Bool.false_ne_true h.1), ?_, ?_⟩
  · apply (Unary.functional_iff states _ (joint (initial .unit) (three .unit))).mpr
    intro e x y h
    rw [three_injective .unit x y h]
  · intro s x y h
    exact (three_injective s x y h) ▸ ((records false).vocabulary.agreement s).refl x

/-- An identification of a and b would identify their successors a and c. -/
theorem not_two (r) : ¬ (records r).vocabulary.SoundProduct (records r).system initial two := by
  intro h
  have k := (Unary.functional_iff states _ (joint (initial .unit) (two .unit))).mp h.1.2.1
  exact Bool.false_ne_true ((joint_iff _ _ _ _).mp (k .unit (x := a) (y := b) rfl)).1

end SHIGURE.Occurrence.FourOccurrences
