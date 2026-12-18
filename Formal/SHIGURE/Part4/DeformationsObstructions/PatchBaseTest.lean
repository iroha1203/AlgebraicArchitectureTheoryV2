import Formal.SHIGURE.Part4.HomologicalFoundations.JetRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # A forbidden base request after Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open Jet
namespace Test
variable (k : Type u) [Field k]

/-- The identity family over the dual numbers has a unique relative lift
along every map of test algebras, including nilpotent quotients. -/
theorem identity_lift {R S : Type v} [CommRing R] [CommRing S]
    [Algebra (RingAt k 2) R] [Algebra (RingAt k 2) S]
    (π : R →ₐ[RingAt k 2] S) (f : RingAt k 2 →ₐ[RingAt k 2] S) :
    ∃! g : RingAt k 2 →ₐ[RingAt k 2] R, π.comp g = f :=
  ⟨Algebra.ofId _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- The identity base point in the dual numbers sends the parameter
to a nonzero infinitesimal. -/
theorem direction :
    (AlgHom.id k (RingAt k 2)) (eps k 2) = eps k 2 ∧ eps k 2 ≠ 0 := by
  refine ⟨rfl, fun h => one_ne_zero (α := k) (top_injective k 1 ?_)⟩
  simp [h]

/-- No formal power series with linear coefficient one can be the image
of the parameter, regardless of all higher coefficients. -/
theorem no_series :
    ¬ ∃ f : RingAt k 2 →ₐ[k] PowerSeries k, PowerSeries.coeff 1 (f (eps k 2)) = 1 := by
  rintro ⟨f, hf⟩
  have h := congrArg f (eps_pow k 2)
  rw [map_pow, map_zero, sq, mul_self_eq_zero] at h
  rw [h, map_zero] at hf
  exact zero_ne_one hf

end Test

end SHIGURE.SmoothPatch
