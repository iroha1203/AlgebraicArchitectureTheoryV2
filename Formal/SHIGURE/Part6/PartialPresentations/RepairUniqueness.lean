import Formal.SHIGURE.Part6.PartialPresentations.RestrictionRepairFiber
import Mathlib.Logic.Equiv.Basic

/-! # External constraints, free parameters and unique repairs (§18.5)

## Implementation notes

Proposition 18.17 uses subsets of a common candidate type, so intersection
models an extra condition and a Cartesian product adds an independent choice.
For Theorem 18.18 the types themselves represent the global and local repair
sets. Separating existence from subsingletonness allows either type to be empty.
Indexing the sigma type by the range of the restriction omits local repairs
with no lift, which would give empty summands if we used the whole codomain.
-/

namespace SHIGURE.Observation.Repair

universe u v
variable {X : Type u} {Y : Type v}

/-- Proposition 18.17. An external condition preserves the at-most-one
property of the original solution set, even if it removes every solution. -/
theorem restrict_subsingleton {S B : Set X} (hS : S.Subsingleton) :
    (S ∩ B).Subsingleton :=
  hS.anti Set.inter_subset_left

/-- Proposition 18.17. A nonempty set of free parameters lets each repair
extend to a pair, while projection always recovers a repair. -/
theorem free_nonempty_iff {S : Set X} {T : Set Y} (hT : T.Nonempty) :
    (S ×ˢ T).Nonempty ↔ S.Nonempty :=
  Set.prod_nonempty_iff.trans (and_iff_left hT)

/-- Proposition 18.17. Two parameter choices above any existing solution
prevent uniqueness in the extended repair set. -/
theorem free_not_subsingleton {S : Set X} {T : Set Y} (hS : S.Nonempty)
    (hT : T.Nontrivial) : ¬ (S ×ˢ T).Subsingleton := by
  intro h
  exact hT.not_subsingleton (Set.snd_image_prod hS T ▸ h.image Prod.snd)

/-- The decomposition in Theorem 18.18 assembles the fibers over the
image of any restriction into the full type of global repairs. -/
def sigmaFiberEquiv (r : X → Y) : (Σ c : Set.range r, ↥(fiber r c.val)) ≃ X :=
  Equiv.sigmaSubtypeFiberEquiv r (Set.range r) (fun x => Set.mem_range_self x)

/-- The assembly map of Theorem 18.18 forgets the image index and the
proof that the global repair lies in the corresponding fiber. -/
theorem sigmaFiberEquiv_apply (r : X → Y) (z : Σ c : Set.range r, ↥(fiber r c.val)) :
    sigmaFiberEquiv r z = z.2.val := rfl

/-- Theorem 18.18. For any restriction of global to local repairs, unique
global existence amounts to one image point with exactly one lift. -/
theorem unique_iff_range_and_fiber_singleton (r : X → Y) :
    Nonempty X ∧ Subsingleton X ↔
      ∃ c, Set.range r = {c} ∧ ∃ x, fiber r c = {x} := by
  constructor
  · rintro ⟨⟨x⟩, hX⟩
    exact ⟨r x, (Set.subsingleton_range r).eq_singleton_of_mem (Set.mem_range_self x),
      x, Set.subsingleton_of_subsingleton.eq_singleton_of_mem ((mem_fiber r _ x).mpr rfl)⟩
  · rintro ⟨c, hr, x, hx⟩
    have eq_x (y : X) : y = x := by
      obtain ⟨⟨⟨d, hd⟩, z⟩, rfl⟩ := (sigmaFiberEquiv r).surjective y
      rw [hr, Set.mem_singleton_iff] at hd
      subst d
      rw [sigmaFiberEquiv_apply]
      exact Set.eq_of_mem_singleton (hx ▸ z.property)
    exact ⟨⟨x⟩, ⟨fun y z => (eq_x y).trans (eq_x z).symm⟩⟩

end SHIGURE.Observation.Repair
