import Formal.SHIGURE.Part6.OverwritePareto.Plans.Parallel
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Observation tests for the finite parallel table

## Implementation notes

Here the initial family is the full line. It is presented to the
algorithm as a freely generated affine family without known equations.
We characterize sufficiency for an arbitrary observation: prescribing
just the first edge requires distinguishing every two inputs.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Query Query.Decision Matrix

variable (R : Type*) [CommRing R]

/-- The full line with no known constraints. -/
abbrev line : Smith.System R 0 1 1 := ⟨0, 1, 0, 0⟩

/-- Any vector is realized in the input system. -/
theorem line_mem (v : Fin 1 → R) : v ∈ domain (line R) := by
  rw [line, domain_unconstrained]
  exact ⟨v, by rw [one_mulVec, zero_add]⟩

/-- Equation (21.21) here reduces to injectivity of the given observation. -/
theorem needs_input {Y : Type*} (o : domain (line R) → Y) :
    Selects o (fun v => (data R).Writes first v.val) ↔ Function.Injective o := by
  rw [selects_iff_common]
  constructor
  · intro h x y e
    obtain ⟨z, hz⟩ := h x
    cases z with
    | none => exact (no_failure R x.val (hz x rfl)).elim
    | some a =>
      apply Subtype.ext
      exact ((first_write R _ _).mp (hz x rfl)).symm.trans ((first_write R _ _).mp (hz y e))
  · intro h x
    refine ⟨some (fun _ => x.val), fun y e => (first_write R _ _).mpr ?_⟩
    exact congrArg Subtype.val (h e)

/-- The two-edge designation needs no information. -/
theorem common_zero {Y : Type*} (o : domain (line R) → Y) :
    Selects o (fun v => (data R).Writes both v.val) :=
  ⟨fun _ => some 0, fun x => both_write R x.val⟩

/-- Scopes with different numbers of unknown columns in the same table. -/
def designated (s : Bool) := if s then both else first

end SHIGURE.Ariadne.Overwrite.FiniteParallel
