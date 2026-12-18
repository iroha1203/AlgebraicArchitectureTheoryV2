import Formal.SHIGURE.Part6.ObservationRevision.DifferenceSupports
import Formal.SHIGURE.Part6.ObservationRevision.SupportSearch

/-! # Pricing the two supports of Example 19.13

## Implementation notes

Use the exact criterion proved for all integer completions to execute
the finite search independently of the affine elimination. In the
second test ξ and η cost nothing. The full set is still excluded.
-/

namespace SHIGURE.Observation.DifferenceRecords

/-- A finite decision obtained from the characterization of all supports. -/
def direct : data.Test question true :=
  fun s => decidable_of_iff (2 ∈ s ∨ (0 ∈ s ∧ 1 ∈ s)) (supports_iff s).symm

/-- Compare plans on the same candidate list for different verification costs. -/
def best (c : Fin 3 → ℕ) : Option (Finset (Fin 3)) :=
  data.optimize question true ⟨[0, 1, 2], by decide⟩ direct c

/-- The computation compares costs with all sufficient choices. -/
theorem best_spec (c) {s} (h : best c = some s) :
    Minimal (data.Supports question true) (s : Set (Fin 3)) ∧
    ∀ t : Finset (Fin 3), data.Supports question true t → ∑ i ∈ s, c i ≤ ∑ i ∈ t, c i :=
  data.optimize_some question true ⟨[0, 1, 2], by decide⟩ direct c (fun _ => Nat.zero_le _) h

/-- With equal positive costs choose ω. With free ξ and η choose both. -/
theorem prices :
    best (fun _ => 1) = some {2} ∧
    best (fun i => if i = 2 then 1 else 0) = some {0, 1} := by decide

/-- A zero-cost superset cannot displace an inclusion-minimal plan. -/
theorem all_free : best (fun _ => 0) ≠ some Finset.univ := by decide

end SHIGURE.Observation.DifferenceRecords
