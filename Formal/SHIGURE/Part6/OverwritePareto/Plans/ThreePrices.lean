import Formal.SHIGURE.Part6.OverwritePareto.Plans.ThreeScopes
import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Nonconvex
import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Algorithm

/-! # Computing the three within-scope minima in §21.14

## Implementation notes

The costs are attached to prescribed sets, chosen before the two
questions can be asked. Each singleton has a different indispensable
question. We compute equation (21.22) from the actual replacement
outputs and compare all attainable pairs via Theorem 21.34.
-/

namespace SHIGURE.Ariadne.Overwrite.TwoReadings

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Correction.Effective Query Query.Decision Query.DecisionTree Matrix
open scoped NNRat

variable (R : Type*) [Field R]

local notation "Q" => Correction.ask (domain (plane R)) (probes (1 : Smith.Mat R 2 2))
local notation "P" => (fun (s : Option (Fin 2)) (v : domain (plane R)) =>
  Primitives.Writes (network R) (target s) (Subtype.val v))

/-- Reading the first coordinate costs three, the second two. -/
def askCost (i : Fin 2) : ℚ≥0 := if i = 0 then 3 else 2

/-- The prescribed singletons cost zero and two. Writing both costs three. -/
def fee : Option (Fin 2) → ℚ≥0
  | some i => if i = 0 then 0 else 2
  | none => 3

/-- At a singleton the matching question alone is a minimizer. -/
theorem minimum_one (i : Fin 2) :
    minimum Q P askCost (some i) = extend (askCost i) := by
  have hs := (sufficient_one R i {i}).mpr (Finset.mem_singleton_self _)
  have h := minimum_of_le (valid := P) (s := some i) (c := askCost) hs (by
    intro t ht
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.singleton_subset_iff.mpr ((sufficient_one R i t).mp ht)) (fun _ _ _ => zero_le _))
  simpa only [rationalCost, Finset.sum_singleton] using h

/-- Writing both edges makes the empty set optimal. -/
theorem minimum_both : minimum Q P askCost none = extend 0 := by
  have h := minimum_of_le (valid := P) (s := none) (c := askCost) (sufficient_both R ∅) (by
    intro t _
    simp only [rationalCost, Finset.sum_empty]
    exact zero_le _)
  simpa only [rationalCost, Finset.sum_empty] using h

/-- The three prices following Theorem 21.34 are obtained by minimizing
the observation cost for each of these prescribed sets. -/
theorem reduced_prices :
    reduced Q P fee askCost = {x | x ∈ Nonconvex.prices} := by
  ext x
  constructor
  · rintro ⟨s, hw, hm⟩
    cases s with
    | none =>
      rw [minimum_both] at hm
      have he : (fee none, 0) = x := Prod.ext hw (extend_injective hm)
      rw [← he]
      decide +kernel
    | some i =>
      rw [minimum_one] at hm
      have he : (fee (some i), askCost i) = x := Prod.ext hw (extend_injective hm)
      rw [← he]
      fin_cases i <;> decide +kernel
  · simp only [Set.mem_setOf_eq, Nonconvex.prices, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · exact ⟨some 0, rfl, minimum_one R 0⟩
    · exact ⟨some 1, rfl, minimum_one R 1⟩
    · exact ⟨none, rfl, minimum_both R⟩

/-- All three and only these three pairs are Pareto minimal among
the prices of all sufficient scopes and query sets. -/
theorem minimal_iff (x : Price) :
    Minimal (· ∈ attainable Q P fee askCost) x ↔ x ∈ Nonconvex.prices := by
  rw [minimal_iff_reduced, reduced_prices]
  exact ⟨fun h => h.1, Nonconvex.minimal_prices x⟩

end SHIGURE.Ariadne.Overwrite.TwoReadings
