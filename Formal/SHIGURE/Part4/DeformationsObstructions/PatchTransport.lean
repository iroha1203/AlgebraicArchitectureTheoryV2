import Formal.SHIGURE.Part4.HomologicalFoundations.FittingIdeal

/-! # Transport of the presentation in Theorem 12.21(3) -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open Fitting
variable {A : Type u} [CommRing A] {M : Type v} {N : Type w}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [Module.FinitePresentation A M] [Module.FinitePresentation A N]

/-- The same matrix presents either of two linearly isomorphic modules. -/
theorem transport (e : M ≃ₗ[A] N) (s : ℕ) :
    fittingIdeal A N s = fittingIdeal A M s := by
  obtain ⟨m,n,D,p,hp,he⟩ := exists_presentation A M
  have h : Function.Exact D.mulVecLin (e.toLinearMap.comp p) := by
    intro x
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,map_eq_zero_iff _ e.injective]
    exact he x
  rw [fittingIdeal_eq D _ (e.surjective.comp hp) h,fittingIdeal_eq D _ hp he]

end SHIGURE.SmoothPatch
