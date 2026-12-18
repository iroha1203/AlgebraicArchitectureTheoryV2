import Formal.SHIGURE.Part6.PartialPresentations.SubsetSearch
import Formal.SHIGURE.Part6.PartialPresentations.SlotTransversal

/-! # Searching for sufficient slots (Theorem 18.12)

## Implementation notes

The test is a separate input. In particular finiteness of the slot type
does not imply decidability of sufficiency. A failed search is equivalent
to an empty edge of (18.4), even when no pair of completions was supplied
by the test.
-/

namespace SHIGURE.Observation

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F} {Z : Type v}
variable [DecidableEq F.Slot] (e : Enumeration F.Slot) (p : ↥P.Comp → Z)
variable (test : ∀ J : Finset F.Slot, Decidable (Sufficient p (J : Set F.Slot)))

/-- A minimum-cardinality observation set or a report of impossibility. -/
def minimumSlots : Option (Finset F.Slot) := e.smallest (P := Sufficient p) test

/-- The search returns an inclusion-minimal transversal of least size. -/
theorem minimumSlots_some {J} (h : minimumSlots e p test = some J) :
    Minimal (Sufficient p) (J : Set F.Slot) ∧ Minimal (Hits (differences p)) (J : Set F.Slot) ∧
      ∀ K : Finset F.Slot, Sufficient p K → J.card ≤ K.card := by
  obtain ⟨hm, hc⟩ := e.smallest_some (P := Sufficient p) test h
  exact ⟨hm, (minimal_sufficient_iff_minimal_hits p _).mp hm, hc⟩

/-- The only obstruction is a pair with distinct outputs and identical slots. -/
theorem minimumSlots_none_iff : minimumSlots e p test = none ↔ ∅ ∈ differences p := by
  rw [minimumSlots, e.smallest_none_iff, empty_mem_differences_iff_not_sufficient_univ]
  refine ⟨fun h => h _, fun h J hj => h ?_⟩
  apply (sufficient_iff _ _).mpr
  exact fun a b he => (sufficient_iff _ J).mp hj a b fun i _ => he i trivial

end SHIGURE.Observation
