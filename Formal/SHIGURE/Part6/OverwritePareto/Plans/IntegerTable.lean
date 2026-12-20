import Formal.SHIGURE.Part6.OverwritePareto.Plans.Parallel
import Formal.SHIGURE.Part6.OverwritePareto.Plans.TableFailure

/-! # An integer table with two admissible scopes

## Implementation notes

This test of Theorem 21.34(2) has two actual inputs. The first
edge starts at the identity while the second translates by zero
or one. Without permission to overwrite, the second input has no
solution. In the larger scope both translations can be reset.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel.Table

open Quiver Network Primitives SHIGURE.Overwrite.Choice
open scoped SHIGURE.Ariadne.Overwrite

/-- The first translation is fixed at zero before the overwrite. -/
def network : Primitives ℤ (Fin 1 → ℤ) (Fin 1 → ℤ) Parallel.cells where
  M _ := LinearEquiv.refl ℤ _
  t₀ := 0
  T := LinearMap.pi fun e => if e = f then 0 else LinearMap.id
  c₀ := 0
  C := 0

/-- The two rows of the input table. -/
def input (x : Bool) : Fin 1 → ℤ := if x then 1 else 0

/-- Empty permission or both edges, with a repeated label. -/
def edges (s : Bool) : List (Edge Unit) := if s then [f, g, f] else []

/-- Exact assignments indexed by the selected edge names. -/
abbrev Values (K : Finset (Edge Unit)) := ↥K → Fin 1 → ℤ

/-- The underlying law is always checked by substitution. -/
abbrev law (K : Finset (Edge Unit)) (x : Bool) (a : Values K) :=
  network.Laws K a (input x)

/-- Without any overwrite the two translations coincide exactly on the first row. -/
theorem unchanged (x : Bool) (a : Values ∅) : law ∅ x a ↔ x = false := by
  change (∀ _ : Unit, ∀ z : Fin 1 → ℤ, (0 + 0) + (z + network.shiftsAfter ∅ a (input x) f) =
    z + network.shiftsAfter ∅ a (input x) g) ↔ _
  rw [Primitives.shiftsAfter_out _ ∅ a _ f (by simp),
    Primitives.shiftsAfter_out _ ∅ a _ g (by simp)]
  have h₁ : network.translations (input x) f = 0 := by
    simp [network, Primitives.translations]
  have h₂ : network.translations (input x) g = input x := by
    simp [network, Primitives.translations, Ne.symm f_ne_g]
  rw [h₁, h₂]
  constructor
  · intro h
    cases x
    · rfl
    · have e := congrFun (h () 0) 0
      simp [input] at e
  · rintro rfl i z
    simp [input]

/-- A common solution over the whole table in the second scope. -/
theorem reset (x : Bool) : valid law (edges true).toFinset x (some ⟨both, 0⟩) := by
  refine valid_some.mpr ⟨by decide, ?_⟩
  change ∀ _ : Unit, ∀ z : Fin 1 → ℤ, (0 + 0) + (z + network.shiftsAfter both 0 (input x) f) =
    z + network.shiftsAfter both 0 (input x) g
  intro _ z
  rw [zero_add, zero_add, Primitives.shiftsAfter_mem _ both _ _ f (by decide),
    Primitives.shiftsAfter_mem _ both _ _ g (by decide)]
  rfl

/-- In the empty scope the two rows need opposite tags. -/
theorem must_read : ¬ ∃ z, ∀ x, valid law (edges false).toFinset x z := by
  rintro ⟨_ | ⟨K, a⟩, h⟩
  · exact valid_none.mp (h false) ⟨∅, Finset.empty_subset _, 0, (unchanged false 0).mpr rfl⟩
  · obtain ⟨hk, bad⟩ := valid_some.mp (h true)
    have : K = ∅ := Finset.subset_empty.mp hk
    subst K
    exact Bool.noConfusion ((unchanged true a).mp bad)

end SHIGURE.Ariadne.Overwrite.FiniteParallel.Table
