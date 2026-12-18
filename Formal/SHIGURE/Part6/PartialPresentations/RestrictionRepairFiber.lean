import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Prod

/-! # Images and fibers of repair restriction (§18.5)

## Implementation notes

Global and local repairs may themselves be subtypes of permitted
corrections satisfying the repair conditions. Use the actual restriction
as a function on these types. Its codomain can have points outside the
image. Only the fiber at the unique image point has to be a singleton.
-/

namespace SHIGURE.Observation.Repair

universe u v
variable {X : Type u} {Y : Type v}

/-- The solution set with an extra external condition is the intersection.
In particular any surviving repair was already available. -/
theorem restrict_nonempty {S B : Set X} (h : (S ∩ B).Nonempty) : S.Nonempty :=
  h.mono Set.inter_subset_left

/-- The repairs above one local result in Theorem 18.18. -/
def fiber (r : X → Y) (c : Y) : Set X := {x | r x = c}

/-- The fiber test can be made by evaluating the restriction. -/
theorem mem_fiber (r : X → Y) (c x) : x ∈ fiber r c ↔ r x = c := Iff.rfl

/-- A local repair lifts precisely when it belongs to the restriction image. -/
theorem fiber_nonempty_iff (r : X → Y) (c) : (fiber r c).Nonempty ↔ c ∈ Set.range r := Iff.rfl

/-- Restriction sends existence forward, including when there are no local repairs. -/
theorem local_of_global (r : X → Y) (h : Nonempty X) : Nonempty Y := h.map r

end SHIGURE.Observation.Repair
