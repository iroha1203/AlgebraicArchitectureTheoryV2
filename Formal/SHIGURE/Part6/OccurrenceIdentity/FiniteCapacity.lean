import Formal.SHIGURE.Part6.OccurrenceIdentity.FiberCardinality
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiberLabels

/-! # Computing the cardinal in Theorem 17.11

## Implementation notes

Compute the maximum of the lengths of the representative lists, starting
at zero. Numbering the representatives gives an attribute into that finite
ordinal. The resulting kernel is the required intersection by the numbering
theorem. Conversely the positions in any list inject into that fiber quotient.
The equality with the cardinal formula requires exhaustive input, but no
chosen enumeration of W and no decidable equality of quotient classes.
-/

namespace SHIGURE.Occurrence

open Cardinal
universe u

variable {X W : Type u} [DecidableEq W] (xs : List X) (p : X → W)
  (θ : Setoid X) [DecidableRel θ.r]

/-- The largest number of classes required in any observed fiber, or zero. -/
def finiteCapacity : ℕ :=
  xs.foldr (fun x n => max (fiberReps xs p θ (p x)).length n) 0

/-- A fiber occurring in the data contributes to the maximum. -/
theorem length_le_finiteCapacity {x : X} (hx : x ∈ xs) :
    (fiberReps xs p θ (p x)).length ≤ finiteCapacity xs p θ := by
  unfold finiteCapacity
  generalize xs = ys at hx ⊢
  -- Keep the complete representative lists fixed while traversing the input.
  suffices ∀ zs : List X, x ∈ zs →
      (fiberReps ys p θ (p x)).length ≤
      zs.foldr (fun z n => max (fiberReps ys p θ (p z)).length n) 0 from this ys hx
  intro zs
  induction zs with
  | nil => simp
  | cons z zs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

variable (all : ∀ x, x ∈ xs)

/-- The realizer in Theorem 17.11. Its code uses only comparisons on finite data. -/
def finiteCode (x : X) : Fin (finiteCapacity xs p θ) :=
  ⟨fiberIndex xs p θ x, lt_of_lt_of_le (fiberIndex_lt xs p θ all x)
    (length_le_finiteCapacity xs p θ (all x))⟩

/-- This computable numbering has exactly the kernel of the choice-based construction. -/
theorem joint_finiteCode :
    joint p (finiteCode xs p θ all) = Setoid.ker p ⊓ θ := by
  apply Setoid.ext
  intro x y
  rw [joint_iff]
  change _ ↔ p x = p y ∧ θ.r x y
  apply and_congr_right
  intro e
  rw [Fin.ext_iff]
  exact fiberIndex_eq_iff xs p θ all e

/-- The positions in a list of representatives inject into the corresponding quotient. -/
theorem length_le_fiber (w : W) :
    ((fiberReps xs p θ w).length : Cardinal.{u}) ≤ #(FiberClasses p θ w) := by
  let f : Fin (fiberReps xs p θ w).length → FiberClasses p θ w :=
    fun i => Quotient.mk _ ⟨_, fiberReps_get_reading xs p θ w i⟩
  have hf : Function.Injective f := by
    intro i j e
    have r := Quotient.exact e
    exact fiberReps_get_injective xs p θ w r
  simpa only [Cardinal.lift_mk_fin, Cardinal.lift_uzero] using Cardinal.lift_mk_le_lift_mk_of_injective hf

/-- The maximum is bounded by the cardinal in (17.5) without any coverage assumption. -/
theorem finiteCapacity_le : (finiteCapacity xs p θ : Cardinal.{u}) ≤ capacity p θ := by
  suffices ∀ ys : List X,
      ((ys.foldr (fun x n => max (fiberReps xs p θ (p x)).length n) 0 : ℕ) : Cardinal.{u}) ≤
        capacity p θ from this xs
  intro ys
  induction ys with
  | nil => exact zero_le _
  | cons x ys ih =>
    rw [List.foldr_cons]
    rcases max_choice (fiberReps xs p θ (p x)).length
        (ys.foldr (fun z n => max (fiberReps xs p θ (p z)).length n) 0) with e | e
    · rw [e]
      exact (length_le_fiber xs p θ (p x)).trans (fiber_le_capacity p θ ⟨_, x, rfl⟩)
    · rwa [e]

include all in
/-- Theorem 17.11, the finite calculation returns the exact cardinal, also for empty input. -/
theorem finiteCapacity_eq : (finiteCapacity xs p θ : Cardinal.{u}) = capacity p θ := by
  apply le_antisymm (finiteCapacity_le xs p θ)
  have h : joint p (finiteCode xs p θ all) ≤ θ :=
    (joint_finiteCode xs p θ all).le.trans inf_le_right
  have k : joint p (fun x => ULift.up.{u} (finiteCode xs p θ all x)) ≤ θ := by
    intro x y e
    obtain ⟨e1, e2⟩ := (joint_iff _ _ _ _).mp e
    exact h ((joint_iff _ _ _ _).mpr ⟨e1, congrArg ULift.down e2⟩)
  simpa only [Cardinal.mk_uLift, Cardinal.lift_mk_fin] using capacity_le p θ _ k

end SHIGURE.Occurrence
