import Formal.SHIGURE.Part6.OverwritePareto.Plans.Pairwise
import Formal.SHIGURE.Part6.OverwritePareto.Plans.TableFailure
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Detecting the three-row obstruction in Theorem 21.34

## Implementation notes

Every nonconstant observation on three rows has fibers of size at
most two, so a different permitted repair can be selected on each.
With a constant observation, each pair still has a common output.
The algorithm must nevertheless reject the schedule and produce
a row whose entire fiber rules out every answer.
-/

namespace SHIGURE.Ariadne.Overwrite.ThreeRows

open Quiver Network Primitives SHIGURE.Overwrite.Choice Query Query.Decision
open scoped SHIGURE.Ariadne.Overwrite

variable (R : Type*) [CommRing R]

/-- For these actual edge sets an observation is sufficient exactly
when it distinguishes at least one pair of inputs. -/
theorem sufficient_iff [Nontrivial R] {B : Type*} (o : Fin 3 → B) :
    Selects o (valid (law R) both) ↔ ∃ i j, o i ≠ o j := by
  rw [selects_iff_common]
  constructor
  · intro h
    by_contra bad
    obtain ⟨z, hz⟩ := h 0
    exact no_common R ⟨z, fun i => hz i (Classical.byContradiction fun e => bad ⟨0, i, e⟩)⟩
  · rintro ⟨i,j,ne⟩ x
    have miss : ∃ u, o u ≠ o x := by
      by_cases e : o i = o x
      · exact ⟨j, fun f => ne (e.trans f.symm)⟩
      · exact ⟨i, e⟩
    obtain ⟨u,hu⟩ := miss
    have small : ∀ k : Fin 3, ∃ s t : Fin 3, ∀ y : Fin 3, y ≠ k → y = s ∨ y = t := by decide
    obtain ⟨s,t,h⟩ := small u
    obtain ⟨r,hs,ht⟩ := pair R s t
    refine ⟨some r, fun y e => ?_⟩
    rcases h y (fun eq => hu ((congrArg o eq).symm.trans e.symm)) with rfl | rfl
    · exact hs
    · exact ht

/-- All three inputs are listed, with no prior success information. -/
def inputs : List (Fin 3) := [0, 1, 2]

/-- The finite representation of the full two-edge permission. -/
def edges (_ : Unit) := [f, g]

/-- Exhaustiveness of the input list. -/
theorem covered : ∀ i, i ∈ inputs := by decide

/-- Both edges are permitted. -/
theorem permitted : (edges ()).toFinset = both := by decide

variable [IsDomain R] [DecidableEq R] (σ : Smith.Strategy R)
  {J : Type*} [DecidableEq J] {A : J → Type*} [∀ j, DecidableEq (A j)]
  (q : ∀ j, Fin 3 → A j) (js : List J)

/-- The table algorithm with either field or integer elimination. -/
def search :=
  (network R).withinScope FiniteParallel.key FiniteParallel.rows (input R) σ q inputs edges

/-- The algorithm accepts exactly the schedules with a nonconstant
question, including schedules where a question occurs repeatedly. -/
theorem search_iff :
    (∃ d, search R σ q () js = some d) ↔ ∃ j ∈ js, ∃ i k, q j i ≠ q j k := by
  have h := ((network R).withinScope_spec FiniteParallel.key FiniteParallel.rows (input R)
    σ q inputs edges covered).some_iff () js
  dsimp only at h
  rw [permitted, sufficient_iff] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨i,k,ne⟩
    by_contra bad
    exact ne (observe_eq_iff.mpr fun j hj => Classical.byContradiction fun e =>
      bad ⟨j, List.mem_toFinset.mp hj, i, k, e⟩)
  · rintro ⟨j,hj,i,k,ne⟩
    exact ⟨i,k,fun e => ne (observe_eq_iff.mp e j (List.mem_toFinset.mpr hj))⟩

/-- With constant answers the algorithm returns a row. Each pair
including that row is repairable, yet the fiber defeats every output. -/
theorem failed (same : ∀ j ∈ js, ∀ i k, q j i = q j k) :
    search R σ q () js = none ∧
      ∃ i, (network R).failedRow FiniteParallel.key FiniteParallel.rows (input R)
        σ q inputs edges () js = some i ∧
        (∀ k, ∃ r, valid (law R) both i (some r) ∧ valid (law R) both k (some r)) ∧
        ∀ z, ∃ y, observe q js.toFinset i = observe q js.toFinset y ∧
          ¬ valid (law R) both y z := by
  have no : search R σ q () js = none := by
    cases eq : search R σ q () js with
    | none => rfl
    | some d =>
      obtain ⟨j,hj,i,k,ne⟩ := (search_iff R σ q js).mp ⟨d, eq⟩
      exact (ne (same j hj i k)).elim
  obtain ⟨i, hi, h⟩ := ((network R).withinScope_reject_iff FiniteParallel.key FiniteParallel.rows
    (input R) σ q inputs edges covered () js).mp no
  rw [permitted] at h
  exact ⟨no, i, hi, pair R i, h⟩

end SHIGURE.Ariadne.Overwrite.ThreeRows
