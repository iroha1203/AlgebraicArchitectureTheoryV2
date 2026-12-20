import Formal.SHIGURE.Part6.RepairObservation.Linear.Output
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Output conditions on an arbitrary observation fiber

Theorems 20.4 and 21.4. An arbitrary family of inputs is allowed here.
This includes unrelated inputs, entire infeasible fibers and empty images.

## Implementation notes

Use the actual image decoder of Section 20.3 with a Boolean or an
optional vector as output. No arbitrary extension outside the image is
needed. For the numerical test the correct general condition is equality
of right hand sides on fibers meeting the solvable locus. Other fibers
require only the common failure symbol.
-/

namespace SHIGURE.Correction

open Query Query.Decision

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)
variable {U A : Type*} (input : U → V) (o : U → A)

/-- Section 21.3. Truth values are determined exactly when there is a
correct Boolean decoder on the actual image. -/
theorem decision_iff :
    Selects o (fun x => E.Decision (input x)) ↔
      Sufficient o (fun x => E.Solvable (input x)) := by
  rw [selects_iff_common]
  constructor
  · intro h x y e
    obtain ⟨z, hz⟩ := h x
    exact propext ((hz x rfl).symm.trans (hz y e))
  · intro h x
    by_cases hx : E.Solvable (input x)
    · exact ⟨true, fun y e => (E.decide_true _).mpr (Eq.mp (h e) hx)⟩
    · exact ⟨false, fun y e => (E.decide_false _).mpr (fun hy => hx (Eq.mpr (h e) hy))⟩

/-- Theorem 20.4 applied to the truth-valued output. -/
theorem decision_factor :
    Selects o (fun x => E.Decision (input x)) ↔
      ∃! g : Set.range o → Prop,
        (fun x => E.Solvable (input x)) = g ∘ Set.rangeFactorization o :=
  (E.decision_iff input o).trans (factor_iff _ _).symm

/-- A common numerical answer implies the same decision on the entire fiber. -/
theorem decision_of_numerical
    (h : Selects o (fun x => E.Valid (input x))) :
    Selects o (fun x => E.Decision (input x)) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨fun b => (g b).isSome, fun x => E.decision_of_valid (hg x)⟩

/-- A solution at a single possible input forces equality of the affine
right hand side with every other input having the same observation. -/
theorem numerical_iff :
    Selects o (fun x => E.Valid (input x)) ↔
      ∀ x y, o x = o y → E.Solvable (input x) → E.rhs (input x) = E.rhs (input y) := by
  rw [selects_iff_common]
  constructor
  · intro h x y e hx
    obtain ⟨z, hz⟩ := h x
    exact E.rhs_eq_of_valid hx (hz x rfl) (hz y e)
  · intro h x
    by_cases hx : E.Solvable (input x)
    · obtain ⟨z, hz⟩ := E.exists_valid (input x)
      exact ⟨z, fun y e => (E.valid_congr (h x y e hx) z).mp hz⟩
    · refine ⟨none, fun y e => (E.valid_none _).mpr (fun hy => hx ?_)⟩
      rw [solvable_iff_mem, ← h y x e.symm hy]
      exact hy

/-- Theorem 21.4. A constant failure report works with no information
when all inputs are impossible. -/
theorem constant_impossible (h : ∀ x, ¬ E.Solvable (input x)) :
    Selects o (fun x => E.Decision (input x)) ∧ Selects o (fun x => E.Valid (input x)) :=
  ⟨⟨fun _ => false, fun x => (E.decide_false _).mpr (h x)⟩,
    ⟨fun _ => none, fun x => h x⟩⟩

end SHIGURE.Correction
