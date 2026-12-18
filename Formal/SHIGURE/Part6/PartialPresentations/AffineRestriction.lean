import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators
import Formal.SHIGURE.Part6.PartialPresentations.RestrictionRepairFiber

/-! # Linear restriction of an affine repair problem (Theorem 18.18)

## Implementation notes

The domain of the restriction is a subtype, retaining the global
equation as evidence. Use all local vectors as the ambient codomain.
Taking the range discards vectors that do not lift. A fiber as a set
of primitive vectors is also available for forming differences.
-/

namespace SHIGURE.Observation.Repair

open Smith Matrix
universe u
variable {R : Type u} [CommRing R] {m n l : ℕ}
variable (M : Mat R m n) (b : Fin m → R) (L : Mat R l n)

/-- The global repair set of (18.6). -/
def solutions : Set (Fin n → R) := {p | M *ᵥ p = b}

/-- Check global membership by the original equation. -/
theorem mem_solutions (p) : p ∈ solutions M b ↔ M *ᵥ p = b := Iff.rfl

/-- Restrict a global solution by the given linear map. -/
def restriction (p : ↥(solutions M b)) : Fin l → R := L *ᵥ p.val

/-- Image membership expressed directly on primitive coordinates. -/
theorem mem_range_iff (c) :
    c ∈ Set.range (restriction M b L) ↔ ∃ p, M *ᵥ p = b ∧ L *ᵥ p = c :=
  ⟨fun ⟨p, h⟩ => ⟨_, p.property, h⟩, fun ⟨p, hp, e⟩ => ⟨⟨p, hp⟩, e⟩⟩

/-- The primitive vectors in the fiber of (18.6). -/
def lifts (c : Fin l → R) : Set (Fin n → R) := {p ∈ solutions M b | L *ᵥ p = c}

/-- Membership in one fiber amounts to the two original equations. -/
theorem mem_lifts (c p) : p ∈ lifts M b L c ↔ M *ᵥ p = b ∧ L *ᵥ p = c := Iff.rfl

/-- Projecting the general restriction fiber to primitive vectors gives all lifts. -/
theorem image_fiber (c) :
    Subtype.val '' fiber (restriction M b L) c = lifts M b L c := by
  ext p
  exact ⟨fun ⟨x, h, he⟩ => he ▸ (show x.val ∈ lifts M b L c from ⟨x.property, h⟩),
    fun h => ⟨⟨_, h.1⟩, h.2, rfl⟩⟩

end SHIGURE.Observation.Repair
