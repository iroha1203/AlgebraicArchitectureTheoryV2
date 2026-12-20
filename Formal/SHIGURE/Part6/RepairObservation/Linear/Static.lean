import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts

/-! # Static and adaptive counts on known affine fibers

## Implementation notes

Theorems 21.4 and 21.6 compare both minima to the same kernel
criterion at a soluble input. With no such point, a common failure
output already works on the empty observation. This formulation
covers the empty fiber and does not require finite query indices.
-/

namespace SHIGURE.Correction

open Query Query.Decision

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)
variable {J : Type*} {A : J → Type*}

/-- API for the all-insoluble case of Theorem 21.6. A single common
answer suffices on the empty set of observations. -/
theorem staticCount_constant {U Z : Type*} (q : ∀ j, U → A j) {valid : U → Z → Prop}
    (z : Z) (ok : ∀ x, valid x z) : staticCount q valid = 0 := by
  have sel : Selects (observe q ((∅ : Finset J) : Set J)) valid :=
    (selects_iff_common _ _).mpr fun _ => ⟨z, fun y _ => ok y⟩
  exact bot_unique (minCount_le (P := fun t : Finset J =>
    Selects (observe q (t : Set J)) valid) (s := ∅) sel)

variable [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)] {F : Set V} {N : Submodule R V}
  (q : ∀ j, V →ₗ[R] A j) (shape : ∀ x : F, ∀ v : V, v ∈ F ↔ v - x.val ∈ N)

include shape in
/-- Theorem 21.6. Empty, insoluble and soluble input fibers all have
equal static and adaptive decision minima, including infinity. -/
theorem decision_staticCount :
    staticCount (ask F q) (fun v => E.Decision v.val) =
      adaptiveCount (ask F q) (fun v => E.Decision v.val) := by
  by_cases h : ∃ x : F, E.Solvable x.val
  · obtain ⟨x, sol⟩ := h
    rw [E.decision_count q shape sol]
    exact staticCount_eq_minCount _ _ _ fun s => E.decides_iff q shape sol s
  · have bad := not_exists.mp h
    rw [(E.impossible_counts q bad).1]
    exact staticCount_constant _ false fun x => (E.decide_false _).mpr (bad x)

include shape in
/-- Theorem 21.6. The same equality holds for the full numerical
output relation without any uniqueness hypothesis on corrections. -/
theorem numerical_staticCount :
    staticCount (ask F q) (fun v => E.Valid v.val) =
      adaptiveCount (ask F q) (fun v => E.Valid v.val) := by
  by_cases h : ∃ x : F, E.Solvable x.val
  · obtain ⟨x, sol⟩ := h
    rw [E.numerical_count q shape sol]
    exact staticCount_eq_minCount _ _ _ fun s => E.corrects_iff q shape sol s
  · have bad := not_exists.mp h
    rw [(E.impossible_counts q bad).2]
    exact staticCount_constant _ none fun x => bad x

end SHIGURE.Correction
