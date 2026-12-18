import Formal.SHIGURE.Part6.PartialPresentations.AffineRestriction
import Formal.SHIGURE.Part6.PartialPresentations.UniqueSolution
import Formal.SHIGURE.Part6.PartialPresentations.RepairUniqueness
import Mathlib.Data.Fin.Tuple.Basic

/-! # Effective lifting and unique existence (Theorem 18.18)

## Implementation notes

Append the rows of the restriction to the global equations, retaining
the original primitive variables. This computes a lift and detects
uniqueness even if no base point was supplied. Zero rows, empty blocks
and a zero-dimensional domain use the same elimination procedure.
-/

namespace SHIGURE.Observation.Repair

open Smith Matrix
universe u
variable {R : Type u} [CommRing R] {m n l : ℕ}
variable (M : Mat R m n) (b : Fin m → R) (L : Mat R l n) (c : Fin l → R)

/-- Combined matrix for testing a proposed restriction value. -/
def stacked : Mat R (m + l) n := Matrix.of (Fin.append M L)

/-- The two row blocks express exactly membership in a fiber. -/
theorem stacked_iff (p) :
    stacked M L *ᵥ p = Fin.append b c ↔ p ∈ lifts M b L c := by
  rw [mem_lifts, funext_iff]
  change (∀ i, Fin.append M L i ⬝ᵥ p = Fin.append b c i) ↔ _
  constructor
  · intro h
    exact ⟨funext fun i => by simpa only [Fin.append_left] using h (Fin.castAdd l i),
      funext fun i => by simpa only [Fin.append_right] using h (Fin.natAdd m i)⟩
  · rintro ⟨hm, hl⟩ i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using congrFun hm i
    | right i => simpa only [Fin.append_right] using congrFun hl i

variable [IsDomain R] [DecidableEq R] (D : Strategy R)

/-- Compute a lift of c using the reduction in Lemma 21.24. -/
def findLift : Option (Fin n → R) :=
  (D.reduce (stacked M L)).solve (Fin.append b c)

/-- A returned vector solves both equations. -/
theorem findLift_some {p} (h : findLift M b L c D = some p) : p ∈ lifts M b L c :=
  (stacked_iff M b L c p).mp ((D.reduce _).solve_some _ h)

/-- Failure detects precisely the complement of the restriction image. -/
theorem findLift_none_iff :
    findLift M b L c D = none ↔ c ∉ Set.range (restriction M b L) := by
  rw [findLift, Form.solve_none_iff, mem_range_iff]
  simp only [stacked_iff, mem_lifts]

/-- Effective image membership, retaining the solver for actual reconstruction. -/
def decideRange : Decidable (c ∈ Set.range (restriction M b L)) :=
  decidable_of_iff (findLift M b L c D ≠ none)
    (not_congr (findLift_none_iff M b L c D) |>.trans not_not)

/-- Unique existence in a specified fiber of (18.6). -/
def decideLift : Decidable (∃! p, p ∈ lifts M b L c) :=
  letI := (D.reduce (stacked M L)).decideUnique (Fin.append b c)
  decidable_of_iff _ (existsUnique_congr (stacked_iff M b L c))

omit [IsDomain R] [DecidableEq R] in
/-- General image and fiber test specialized to primitive vectors. -/
theorem unique_iff_singletons :
    (∃! p, M *ᵥ p = b) ↔ ∃ c, Set.range (restriction M b L) = {c} ∧
      ∃ x, fiber (restriction M b L) c = {x} := by
  rw [← unique_iff_range_and_fiber_singleton]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h.exists
    exact ⟨⟨⟨p, hp⟩⟩, ⟨fun x y => Subtype.ext (h.unique x.property y.property)⟩⟩
  · rintro ⟨⟨p⟩, h⟩
    exact ⟨_, p.property, fun x hx => congrArg Subtype.val (h.elim ⟨x, hx⟩ p)⟩

/-- Decide the combined singleton condition without enumerating the image. -/
def decideSingletons : Decidable (∃ c, Set.range (restriction M b L) = {c} ∧
    ∃ x, fiber (restriction M b L) c = {x}) :=
  letI := (D.reduce M).decideUnique b
  decidable_of_iff _ (unique_iff_singletons M b L)

end SHIGURE.Observation.Repair
