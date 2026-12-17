import Formal.SHIGURE.Part4.Ariadne.AffineTowerKernel

/-! # Composition and factorization in the affine tower of Theorem 11.13

Multiplication applies the right-hand map first. The translation
coordinate is obtained by evaluation at zero in the given vector space.
These formulas hold in arbitrary dimension.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
universe u v
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- Theorem 11.13. Composing two primitive affine operations transports
the first translation by the linear part of the second operation. -/
theorem mul_components (h g : A ≃ᵃ[k] A) :
    (h * g).linear = h.linear * g.linear ∧ (h * g) 0 = h.linear (g 0) + h 0 :=
  ⟨map_mul AffineEquiv.linearHom h g, evaluate h (g 0)⟩

/-- Theorem 11.13. Evaluating the inverse operation at the image of
zero determines the translation of the inverse. -/
theorem inv_components (g : A ≃ᵃ[k] A) :
    (g⁻¹).linear = g.linear⁻¹ ∧ g⁻¹ 0 = -(g.linear⁻¹ (g 0)) := by
  refine ⟨map_inv AffineEquiv.linearHom g, ?_⟩
  exact eq_neg_of_add_eq_zero_right
    ((evaluate g⁻¹ (g 0)).symm.trans (g.symm_apply_apply 0))

/-- Theorem 11.13. For any lift `g`, the opcartesian factor of `l`
is computed by precomposing with the inverse lift. -/
theorem factor_iff (h g l : A ≃ᵃ[k] A) :
    h * g = l ↔ h = l * g⁻¹ :=
  eq_mul_inv_iff_mul_eq.symm

/-- Theorem 11.13. Each factorization downstairs through the projection
of `g` has a unique factor upstairs with the prescribed linear part. -/
theorem unique_factor_over (g l : A ≃ᵃ[k] A) (N : A ≃ₗ[k] A)
    (hl : N * g.linear = l.linear) :
    ∃! h : A ≃ᵃ[k] A, h.linear = N ∧ h * g = l := by
  refine ⟨l * g⁻¹, ⟨?_, (factor_iff _ g l).mpr rfl⟩, fun h hh => (factor_iff h g l).mp hh.2⟩
  rw [(mul_components l g⁻¹).1, (inv_components g).1]
  exact (eq_mul_inv_iff_mul_eq.mpr hl).symm

end SHIGURE.Ariadne.AffineTower
