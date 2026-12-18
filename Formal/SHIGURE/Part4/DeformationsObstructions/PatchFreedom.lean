import Formal.SHIGURE.Part4.DeformationsObstructions.PatchExistence

/-! # A free coordinate can change the lift in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial
open scoped Ideal.Quotient

namespace Test
open Ideal.Quotient
variable {B : Type} [CommRing B] {N : Ideal B}

/-- One dependent variable equated to one free variable. -/
def diagonal (B : Type) [CommRing B] : Fin 1 → MvPolynomial (Fin 1 ⊕ Unit) B :=
  fun _ => X (.inl 0) - X (.inr ())

/-- The zero solution is a chart point even modulo an arbitrary ideal. -/
theorem zero_point (N : Ideal B) :
    ∃ f : Chart (diagonal B) (Equiv.refl _) →ₐ[B] B ⧸ N,
      values _ (Equiv.refl _) f = 0 := by
  have h (i) : aeval (0 : Fin 1 ⊕ Unit → B ⧸ N) (diagonal B i) = 0 := by
    rw [diagonal,map_sub,aeval_X,aeval_X,Pi.zero_apply,Pi.zero_apply,sub_zero]
  have hu : IsUnit (minor (diagonal B) (Equiv.refl _) (0 : Fin 1 ⊕ Unit → B ⧸ N)) := by
    rw [minor,Matrix.det_fin_one,Matrix.submatrix_apply,full_apply,diagonal,
      Equiv.refl_apply,map_sub,pderiv_X_self,pderiv_X_of_ne (by simp),sub_zero,map_one]
    exact isUnit_one
  exact ⟨_,values_point _ _ _ h hu⟩

/-- The map itself need not be unique before fixing the free lift. -/
theorem different_lifts (hn : IsNilpotent N) {r : B} (hr : r ∈ N) (hne : r ≠ 0) :
    ∃ a b : Chart (diagonal B) (Equiv.refl _) →ₐ[B] B,
      (mkₐ B N).comp a = (mkₐ B N).comp b ∧ a ≠ b := by
  obtain ⟨f,hf⟩ := zero_point N
  obtain ⟨a,⟨ha,ea⟩,_⟩ := nilpotent _ _ f (fun _ => r) (by
    rw [hf]; exact funext fun _ => eq_zero_iff_mem.mpr hr) hn
  obtain ⟨b,⟨hb,eb⟩,_⟩ := nilpotent _ _ f 0 (by
    rw [hf]; exact funext fun _ => map_zero _) hn
  refine ⟨a,b,ha.trans hb.symm,?_⟩
  rintro rfl
  exact hne (congrFun (ea.symm.trans eb) ())

end Test

end SHIGURE.SmoothPatch
