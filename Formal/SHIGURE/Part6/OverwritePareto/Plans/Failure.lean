import Formal.SHIGURE.Part6.OverwritePareto.Plans.Family
import Formal.SHIGURE.Part6.RepairObservation.Plans.Counterexample

/-! # Negative data for prescribed overwrites

## Implementation notes

For each rejected test in Theorem 21.34, rerun just its elimination
and the scan of the selected observation kernel. Return the two input
vectors in the original coordinates. The points may have equal
feasibility tags, since two feasible inputs can require different
replacements.
-/

namespace SHIGURE.Overwrite.Pareto

open Correction.Effective Matrix Smith Query Query.Enumeration
universe r j a
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
  {n k l p m : ℕ} {J : Type j} [LinearOrder J]
  (L : Smith.System R l n k) (D : Mat R m p) (B : Mat R m n) (b : Fin m → R)
  (σ : Strategy R) (O : Rows R J n) (js : List J)

/-- A soluble input and its translate along the first hidden direction
that changes the required right hand side, if these exist. -/
def failureData : Option ((Fin n → R) × (Fin n → R)) :=
  (L.solve σ).bind fun a =>
    ((atPoint L D B b σ a).numericalWitness σ O js.toFinset).map
      fun pair => (pair.1, pair.1 + pair.2)

omit [IsDomain R] in
/-- No pair can be extracted from an inconsistent input system. -/
theorem failureData_empty (h : L.solve σ = none) :
    failureData L D B b σ O js = none := by
  rw [failureData, h, Option.bind_none]

/-- The two returned points belong to the original input family.
Their readings agree, and no single replacement or impossibility
answer works at both. -/
theorem failureData_some {x y} (h : failureData L D B b σ O js = some (x, y)) :
    x ∈ domain L ∧ y ∈ domain L ∧ O.Matches js.toFinset (O.A *ᵥ x) y ∧
      (equation D B b).Solvable x ∧
      ¬ ∃ z, (equation D B b).Valid x z ∧ (equation D B b).Valid y z := by
  obtain ⟨a, ha, pair⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v, u⟩, hv, e⟩ := Option.map_eq_some_iff.mp pair
  cases e
  have result := (atPoint L D B b σ a).numericalWitness_some σ O js.toFinset hv
  rwa [atPoint_family L D B b σ ha, atPoint_equation] at result

/-- Once the family is nonempty the pair is produced exactly when
the numerical decoder rejects the particular schedule. -/
theorem failureData_iff {A : J → Type a} (lift : ∀ j, A j → R)
    {a} (ha : L.solve σ = some a) :
    (∃ x y, failureData L D B b σ O js = some (x, y)) ↔
      (atPoint L D B b σ a).numericalDecoder σ O lift js = none := by
  let P := atPoint L D B b σ a
  rw [failureData, ha, Option.bind_some]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨⟨v, u⟩, pair, _⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z, hz, hu⟩ := Option.bind_eq_some_iff.mp pair
    obtain ⟨w, hw, _⟩ := Option.map_eq_some_iff.mp hu
    exact (fromScan_none_iff _ _ _ _ _).mpr ⟨⟨z, hz⟩, w, hw⟩
  · intro h
    obtain ⟨v, u, pair, _⟩ := P.rejected_numerical σ O lift js h
    exact ⟨v, v + u, Option.map_eq_some_iff.mpr ⟨(v, u), pair, rfl⟩⟩

end SHIGURE.Overwrite.Pareto
