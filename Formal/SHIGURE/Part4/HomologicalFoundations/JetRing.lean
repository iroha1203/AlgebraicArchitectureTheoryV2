import Mathlib.RingTheory.AdjoinRoot

/-!
# Truncated polynomial rings in Example 12.3

Implementation notes. Use the quotient by the principal ideal (Xⁿ)
itself, with the universal algebra map supplied by AdjoinRoot.
-/

noncomputable section
namespace SHIGURE.Jet
open Polynomial
universe u
variable (k : Type u) [CommRing k]

/-- The coefficient ring k[ε]/(εⁿ) of Example 12.3. -/
abbrev RingAt (n : ℕ) := AdjoinRoot ((X : k[X]) ^ n)

/-- The class of the indeterminate. -/
def eps (n : ℕ) : RingAt k n := AdjoinRoot.root (X ^ n)

/-- The defining relation in the truncated polynomial ring. -/
theorem eps_pow (n : ℕ) : (eps k n) ^ n = 0 := by
  rw [eps, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- The reduction from the third to the second power in Example 12.3. -/
def reduce : RingAt k 3 →ₐ[k] RingAt k 2 :=
  AdjoinRoot.algHomOfDvd k _ _ (pow_dvd_pow X (by decide : 2 ≤ 3))

/-- Reduction preserves the distinguished parameter. -/
theorem reduce_eps : reduce k (eps k 3) = eps k 2 :=
  AdjoinRoot.algHomOfDvd_root _ _ _

/-- Reduction acts on polynomials by retaining the same representative. -/
theorem reduce_mk (p : k[X]) :
    reduce k (AdjoinRoot.mk (X ^ 3) p) = AdjoinRoot.mk (X ^ 2) p := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
  exact congrArg (fun z => aeval z p) (reduce_eps k)

/-- Every class modulo X² lifts modulo X³. -/
theorem reduce_surjective : Function.Surjective (reduce k) := by
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p => exact ⟨_, reduce_mk k p⟩

/-- Multiplication by the highest surviving power kills the nonconstant part. -/
theorem top_mul (n : ℕ) (p : k[X]) :
    eps k (n+1) ^ n * AdjoinRoot.mk (X ^ (n+1)) p =
      algebraMap k (RingAt k (n+1)) (p.coeff 0) * eps k (n+1) ^ n := by
  obtain ⟨q, hq⟩ := (X_dvd_iff (f := p - C (p.coeff 0))).mpr (by simp)
  conv_lhs => rhs; arg 2; rw [sub_eq_iff_eq_add.mp hq]
  rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, mul_add, ← mul_assoc]
  change eps k (n+1) ^ n * eps k (n+1) * _ + _ = _
  rw [← pow_succ, eps_pow, zero_mul, zero_add, mul_comm]
  rfl

/-- The top coefficient is unique, without any hypothesis on k. -/
theorem top_injective (n : ℕ) : Function.Injective
    (fun c : k => algebraMap k (RingAt k (n+1)) c * eps k (n+1) ^ n) := by
  intro a b hab
  have he : AdjoinRoot.mk (X ^ (n+1)) (C a * X ^ n) =
      AdjoinRoot.mk (X ^ (n+1)) (C b * X ^ n) := by
    rw [map_mul, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
    exact hab
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_eq_mk.mp he
  have h := congrArg (fun f : k[X] => f.coeff n) hp
  simpa [coeff_X_pow_mul', sub_eq_zero] using h

end SHIGURE.Jet
