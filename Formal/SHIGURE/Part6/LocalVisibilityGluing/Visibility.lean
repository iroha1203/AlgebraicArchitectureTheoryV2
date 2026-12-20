import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Mathlib.Data.Set.Restrict

/-! # Local visibility on the objects reached by admissible changes

Setting 20.18 and the visibility test of Construction 20.21.

## Implementation notes

The image forgets the choice of change record before testing visibility.
Working directly on a type of records could give a different test if an
evaluation inspected the record. We derive the equivalent test for maps
which read the reached object. The public decoder is defined only on the
range, so an empty candidate family needs no default output.
-/

namespace SHIGURE.LocalVisibility

universe a x o z w
variable {A : Type a} {X : Type x} {O : Type o} {Z : Type z}

/-- Setting 20.18. The objects reached from a fixed base by records in `H`. -/
def targets (H : Set A) (change : A → X) : Set X := change '' H

/-- Membership API for the change orbit, with arbitrary multiplicity of records. -/
theorem mem_targets {H : Set A} {change : A → X} {x : X} :
    x ∈ targets H change ↔ ∃ a ∈ H, change a = x := Iff.rfl

/-- Setting 20.18. The whole evaluation factors through the actual public image. -/
def Visible (r : X → O) (e : X → Z) : Prop :=
  ∃ f : Set.range r → Z, e = f ∘ Set.rangeFactorization r

/-- Theorem 20.4 on the candidate family of Setting 20.18. -/
theorem visible_iff (r : X → O) (e : X → Z) : Visible r e ↔ Query.Sufficient r e := by
  constructor
  · rintro ⟨f, rfl⟩ x y h
    exact congrArg f (Subtype.ext h)
  · intro h
    exact ((Query.factor_iff r e).mpr h).exists

/-- Uniqueness in Setting 20.18 holds without extending the public decoder. -/
theorem Visible.unique {r : X → O} {e : X → Z} (h : Visible r e) :
    ∃! f : Set.range r → Z, e = f ∘ Set.rangeFactorization r :=
  (Query.factor_iff r e).mpr ((visible_iff r e).mp h)

/-- A pair of candidates with equal readings and different evaluations
disproves visibility in Setting 20.18. -/
theorem not_visible_of_pair {r : X → O} {e : X → Z} {x y : X}
    (hr : r x = r y) (he : e x ≠ e y) : ¬ Visible r e :=
  fun h => he ((visible_iff r e).mp h hr)

/-- Testing the observations on records gives exactly the test on reached
objects when both readings are functions of the reached object. -/
theorem visible_targets_iff (H : Set A) (change : A → X) (r : X → O) (e : X → Z) :
    Visible ((targets H change).restrict r) ((targets H change).restrict e) ↔
      Visible (H.restrict (r ∘ change)) (H.restrict (e ∘ change)) := by
  rw [visible_iff, visible_iff]
  constructor
  · intro h a b hab
    exact @h ⟨change a, a, a.property, rfl⟩ ⟨change b, b, b.property, rfl⟩ hab
  · rintro h ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ hab
    exact @h ⟨a, ha⟩ ⟨b, hb⟩ hab

/-- API for §20.11. Refining the public reading preserves visibility. -/
theorem Visible.refine {r : X → O} {e : X → Z} (h : Visible r e)
    {O' : Type w} {r' : X → O'} (h' : ∀ ⦃x y⦄, r' x = r' y → r x = r y) :
    Visible r' e :=
  (visible_iff r' e).mpr (((visible_iff r e).mp h).refine h')

/-- Construction 20.21. A visible evaluation determines the inverse image
of the allowed set on every candidate, including candidates which fail a Law. -/
theorem Visible.preimage {r : X → O} {e : X → Z} (h : Visible r e) (ok : Set Z) :
    ∃! accepted : Set (Set.range r), e ⁻¹' ok = Set.rangeFactorization r ⁻¹' accepted := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨f ⁻¹' ok, rfl, ?_⟩
  intro t ht
  apply Set.ext
  rintro ⟨_, x, rfl⟩
  exact (Set.ext_iff.mp ht x).symm

end SHIGURE.LocalVisibility
