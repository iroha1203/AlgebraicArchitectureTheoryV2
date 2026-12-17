import Formal.SHIGURE.Part4.Ariadne.AffineBasisData
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Unique recovery from basis evaluations in Theorem 11.13

## Implementation notes

The finite presentation uses one value at zero and one per basis vector.
A table indexed by all points could be infinite over an infinite field.
The subtype records exactly the invertibility test for raw values.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
universe u v i
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {ι : Type i} (b : Module.Basis ι k A)

/-- Theorem 11.13. Equality of samples determines both the translation
and the linear action on every vector, for any chosen basis. -/
theorem sample_injective : Function.Injective (sample b) := by
  intro f g h
  have h0 : f 0 = g 0 := congrArg Prod.fst h
  have hM := congrArg (columns b) h
  rw [columns_sample, columns_sample] at hM
  apply AffineEquiv.ext
  intro x
  have hx : f.linear x = g.linear x := LinearMap.congr_fun hM x
  rw [evaluate f x, evaluate g x, h0, hx]

/-- The converse to `realize_sample` for Theorem 11.13. Invertibility of
the generated linear part suffices to interpolate every prescribed value. -/
theorem sample_realize (v : A × (ι → A)) (h : Function.Bijective (columns b v)) :
    sample b (realize b v h) = v := by
  apply Prod.ext
  · change v.1 + columns b v 0 = v.1
    rw [map_zero, add_zero]
  · funext j
    change v.1 + columns b v (b j) = v.2 j
    rw [column_at, add_comm, sub_add_cancel]

/-- Theorem 11.13. A raw sample comes from a unique invertible affine
operation exactly when the differences from its origin value give a bijection. -/
theorem existsUnique_sample_iff (v : A × (ι → A)) :
    (∃! g : A ≃ᵃ[k] A, sample b g = v) ↔ Function.Bijective (columns b v) := by
  constructor
  · rintro ⟨g, rfl, _⟩
    exact regular b g
  · intro h
    refine ⟨realize b v h, sample_realize b v h, ?_⟩
    intro g hg
    exact sample_injective b (hg.trans (sample_realize b v h).symm)

/-- The finite-dimensional hypothesis of Theorem 11.13 provides a basis
with exactly `finrank k A` indices, including the empty basis in dimension zero. -/
def finiteSampleEquiv (k : Type u) (A : Type v) [Field k] [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] :
    (A ≃ᵃ[k] A) ≃ {v : A × (Fin (Module.finrank k A) → A) //
      Function.Bijective (columns (Module.finBasis k A) v)} where
  toFun g := ⟨sample (Module.finBasis k A) g, regular (Module.finBasis k A) g⟩
  invFun v := realize (Module.finBasis k A) v.val v.property
  left_inv := realize_sample (Module.finBasis k A)
  right_inv v := Subtype.ext (sample_realize (Module.finBasis k A) v.val v.property)

end SHIGURE.Ariadne.AffineTower
