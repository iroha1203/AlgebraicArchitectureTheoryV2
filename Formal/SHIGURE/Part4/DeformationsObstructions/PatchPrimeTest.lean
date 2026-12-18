import Formal.SHIGURE.Part4.HomologicalFoundations.FittingExamples

/-! # A full Fitting ideal without a lift after Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open Fitting
namespace Test

/-- This failure of lifting occurs for an actual square-zero ideal,
as required for a test of infinitesimal lifting. -/
theorem kernel_square (p : ℕ) [Fact p.Prime] :
    let π := (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toIntAlgHom
    RingHom.ker π ^ 2 = ⊥ := by
  intro π
  have divides (x : ZMod (p ^ 2)) (h : x ∈ RingHom.ker π) : p ∣ x.val := by
    change ZMod.cast x = (0 : ZMod p) at h
    rw [← ZMod.natCast_val,ZMod.natCast_eq_zero_iff] at h
    exact h
  rw [sq (RingHom.ker π),eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  have h : p ^ 2 ∣ x.val * y.val := by
    conv_lhs => rw [sq p]
    exact Nat.mul_dvd_mul (divides x hx) (divides y hy)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_val,ZMod.natCast_val,
    ZMod.cast_id,ZMod.cast_id] at h
  exact Ideal.mem_bot.mpr h

/-- Reduction modulo p is surjective, but the identity point has no
lift as an integer-algebra map despite the full zeroth Fitting ideal. -/
theorem no_section (p : ℕ) [Fact p.Prime] :
    let π := (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toIntAlgHom
    letI := KaehlerDifferential.subsingleton_of_surjective ℤ (ZMod p)
      (ZMod.ringHom_surjective _)
    letI := Module.finitePresentation_of_finite (ZMod p) (KaehlerDifferential ℤ (ZMod p))
    Function.Surjective π ∧ fittingIdeal (ZMod p) (KaehlerDifferential ℤ (ZMod p)) 0 = ⊤ ∧
      ¬ ∃ f : ZMod p →ₐ[ℤ] ZMod (p ^ 2), π.comp f = AlgHom.id ℤ (ZMod p) := by
  refine ⟨ZMod.castHom_surjective (dvd_pow_self p (by decide : 2 ≠ 0)), (prime_field_no_lift p).1, ?_⟩
  rintro ⟨f, _⟩
  exact (prime_field_no_lift p).2.false f.toRingHom

end Test

end SHIGURE.SmoothPatch
