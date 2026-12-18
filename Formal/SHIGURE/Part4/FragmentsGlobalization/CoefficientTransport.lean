import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientProduct

/-! # Exactness in the original coordinates -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- Translate the exact product sequence along the three coordinate maps. -/
theorem transport (S : ShortComplex (ModuleCat.{0} ℤ))
    (u : S.X₁ ≃+ (ℕ → ℤ)) (v : S.X₂ ≃+ (ℕ → Local)) (w : S.X₃ ≃+ (ℕ → away 6))
    (h : ∀ x, v (S.f x) = each diagonal (u x))
    (k : ∀ x, w (S.g x) = each gap (v x)) : S.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun x y e =>
    u.injective (each_mono ((h x).symm.trans ((congrArg v e).trans (h y))))
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
    intro x
    obtain ⟨y,hy⟩ := each_onto (w x)
    exact ⟨v.symm y,w.injective (by rw [k,v.apply_symm_apply,hy])⟩)
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (by
    intro x
    constructor
    · intro hx
      have hz : each gap (v x) = 0 := (k x).symm.trans ((congrArg w hx).trans (map_zero _))
      obtain ⟨y,hy⟩ := (exact_product _).mp hz
      exact ⟨u.symm y,v.injective (by rw [h,u.apply_symm_apply,hy])⟩
    · rintro ⟨y,rfl⟩
      exact w.injective (by rw [k,h,map_zero]; exact exact_product.apply_apply_eq_zero _))

end SHIGURE.Coefficient
