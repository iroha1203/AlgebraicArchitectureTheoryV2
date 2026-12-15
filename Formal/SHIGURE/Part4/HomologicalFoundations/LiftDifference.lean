import Mathlib.Algebra.Exact
import Mathlib.Algebra.Module.PUnit
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Comparison maps in Appendix C.3

On the split resolution of ℤ, two lifts of the identity differ by the identity
in degree one. The preceding homotopy term accounts for this entire difference.

## Implementation notes

The claim about the image of the next differential concerns individual linear
maps. We use `Function.Exact` and `LinearMap.range` directly on the two nonzero
terms, since passing to homology would lose the degree-one difference.
`Unit` represents the zero module in degrees two and above.
-/

namespace SHIGURE.DerivedTensor.SplitResolution

local notation "ε" => (LinearMap.fst ℤ ℤ ℤ)
local notation "d₁" => (LinearMap.inr ℤ ℤ ℤ)
local notation "d₂" => (0 : Unit →ₗ[ℤ] ℤ)
local notation "g₀" => (LinearMap.comp (LinearMap.inl ℤ ℤ ℤ) ε)
local notation "g₁" => (0 : ℤ →ₗ[ℤ] ℤ)
local notation "h₀" => (LinearMap.snd ℤ ℤ ℤ)

/-- The free resolution for the C.3 example has differential `t ↦ (0,t)`
and augmentation `(x,y) ↦ x`. -/
theorem free_resolution :
    Module.Free ℤ Unit ∧ Module.Free ℤ ℤ ∧ Module.Free ℤ (ℤ × ℤ) ∧
    Function.Exact d₂ d₁ ∧ Function.Exact d₁ ε ∧ Function.Surjective ε :=
  ⟨inferInstance, inferInstance, inferInstance,
    (LinearMap.exact_zero_iff_injective Unit d₁).mpr LinearMap.inr_injective,
    LinearMap.exact_iff.mpr (LinearMap.ker_fst ℤ ℤ ℤ), LinearMap.fst_surjective⟩

/-- In C.3 both the identity and the projection onto the first summand
commute with the differential and lift the identity on ℤ. -/
theorem comparison_lifts :
    ε ∘ₗ LinearMap.id = LinearMap.id ∘ₗ ε ∧
    d₁ ∘ₗ LinearMap.id = LinearMap.id ∘ₗ d₁ ∧
    d₂ ∘ₗ LinearMap.id = LinearMap.id ∘ₗ d₂ ∧
    ε ∘ₗ g₀ = LinearMap.id ∘ₗ ε ∧
    d₁ ∘ₗ g₁ = g₀ ∘ₗ d₁ ∧
    d₂ ∘ₗ LinearMap.id = g₁ ∘ₗ d₂ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Counterexample to degreewise image containment in C.3. Already the
generator `1` maps outside the image of the next differential. -/
theorem difference_not_mem_range :
    LinearMap.id - g₁ = LinearMap.id ∧ LinearMap.range d₂ = ⊥ ∧
    (LinearMap.id - g₁ : ℤ →ₗ[ℤ] ℤ) 1 ∉ LinearMap.range d₂ := by
  refine ⟨sub_zero _, LinearMap.range_zero, ?_⟩
  rw [sub_zero, LinearMap.id_apply, LinearMap.range_zero, Submodule.mem_bot]
  exact one_ne_zero

/-- The second projection gives the C.3 chain homotopy, with all higher
components zero. The corrected degree-one difference lies in `range d₂`. -/
theorem comparison_homotopy :
    LinearMap.id - g₀ = d₁ ∘ₗ h₀ ∧
    LinearMap.id - g₁ = h₀ ∘ₗ d₁ ∧
    LinearMap.range (LinearMap.id - g₁ - h₀ ∘ₗ d₁) ≤ LinearMap.range d₂ := by
  have h : LinearMap.id - g₁ = h₀ ∘ₗ d₁ := sub_zero _
  refine ⟨?_, h, ?_⟩
  · apply LinearMap.ext
    intro p
    exact Prod.ext (sub_self p.1) (sub_zero p.2)
  · rw [h, sub_self, LinearMap.range_zero]
    exact bot_le

end SHIGURE.DerivedTensor.SplitResolution
