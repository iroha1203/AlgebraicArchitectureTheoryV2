import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelative
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCellTest

/-! # Permission tests for the two integer loops in Section 12.4

## Implementation notes

The empty fixed part isolates the two conditions in (11.4). Negation
makes the vertex differential nonzero even though both endpoints coincide.
The identity loop stays available when the negation loop is forbidden.
-/

noncomputable section
namespace SHIGURE.AffineReduction.Test
open Ariadne

/-- The loop whose transport negates every integer. -/
def negativeLoop : Edge Unit := ⟨(), (), true⟩

/-- Only the negation loop needs explicit permission in (11.4). -/
def loopLayout : Layout (compareWith backward) where
  P := {
    vertices := ∅
    edges := ∅
    faces := ∅
    triples := ∅
    edge := fun _ h => False.elim h
    face := fun _ h => False.elim h
    triple := fun _ h => False.elim h
  }
  candidates := {negativeLoop}
  outside _ _ h := False.elim h

/-- An empty scope tests exactly one coordinate of the edge correction. -/
theorem allowed_empty_iff (h : signs.Values) :
    h ∈ signs.allowed (compareWith backward) loopLayout ∅ ↔ h negativeLoop = 0 := by
  rw [signs.permitted]
  constructor
  · exact fun a => a.2 ⟨negativeLoop, rfl⟩ (fun k => k)
  · intro a
    refine ⟨fun _ h => False.elim h, fun e _ => ?_⟩
    have he : e.val = negativeLoop := e.property
    rw [he, a]

/-- A translation on the identity loop survives the empty scope. -/
theorem identity_correction_allowed :
    (show signs.Values from fun e => if e.2.2 then 0 else (1 : ℤ)) ∈
      signs.allowed (compareWith backward) loopLayout ∅ :=
  (allowed_empty_iff _).mpr rfl

/-- Moving that translation to the negation loop fails the degree-one test. -/
theorem negative_correction_forbidden :
    (show signs.Values from fun e => if e.2.2 then (1 : ℤ) else 0) ∉
      signs.allowed (compareWith backward) loopLayout ∅ := by
  intro h
  exact (by decide : (1 : ℤ) ≠ 0) ((allowed_empty_iff _).mp h)

/-- With the candidate selected, every edge correction passes (11.4). -/
theorem correction_allowed_univ (h : signs.Values) :
    h ∈ signs.allowed (compareWith backward) loopLayout Set.univ := by
  rw [signs.permitted]
  exact ⟨fun _ h => False.elim h, fun _ h => (h trivial).elim⟩

/-- The free vertex carries a unit translation in degree zero. -/
def unitVertex : signs.C0 := fun _ => (1 : ℤ)

/-- The two endpoint terms of (11.3) add on the negation loop. -/
theorem unitVertex_d0 : signs.d0 unitVertex negativeLoop = (2 : ℤ) := by
  change (1 : ℤ) - (-1) = 2
  decide

/-- The differential alone excludes the free vertex change in (11.4). -/
theorem unitVertex_forbidden :
    unitVertex ∉ signs.vertices (compareWith backward) loopLayout ∅ := by
  rw [signs.vertex_iff, allowed_empty_iff, unitVertex_d0]
  exact fun h => (by decide : (2 : ℤ) ≠ 0) h.2

/-- Granting permission admits the same vertex change and its differential. -/
theorem unitVertex_allowed :
    unitVertex ∈ signs.vertices (compareWith backward) loopLayout Set.univ := by
  rw [signs.vertex_iff]
  exact ⟨fun _ h => False.elim h, correction_allowed_univ _⟩

end SHIGURE.AffineReduction.Test
