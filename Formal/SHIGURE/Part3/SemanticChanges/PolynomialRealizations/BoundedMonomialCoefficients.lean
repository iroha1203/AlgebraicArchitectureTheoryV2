import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Finite monomial coefficients for a total-degree bound

The coefficient coordinates in Proposition 7.9 retain the constant monomial
and allow zero rings. Finiteness comes from the finite input-coordinate type,
independently of the coefficient ring. The polynomial module is mathlib's
`restrictTotalDegree`, with its existing restricted monomial basis.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

/-- A monomial satisfying the prescribed total-degree bound, including degree zero. -/
abbrev BoundedMonomial (I : Type u) (d : ℕ) :=
  {ν : I →₀ ℕ // ν.sum (fun _ e => e) ≤ d}

/-- A bounded-total-degree monomial has only finitely many choices on finite inputs. -/
instance boundedMonomial_finite (I : Type u) [Finite I] (d : ℕ) :
    Finite (BoundedMonomial I d) := by
  classical
  have finite_box : Set.Finite {ν : I →₀ ℕ | ∀ i, ν i ≤ d} :=
    (Set.Finite.pi' fun _ : I => Set.finite_le_nat d).preimage DFunLike.coe_injective.injOn
  apply (finite_box.subset ?_).to_subtype
  intro ν hν i
  by_cases hi : ν i = 0
  · exact hi.trans_le (Nat.zero_le d)
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi)).trans hν

variable (R : Type u) [CommRing R] (I : Type u) [Finite I] (d : ℕ)

/-- Proposition 7.9: bounded coefficient arrays and bounded polynomials are the
same linear data, via mathlib's actual restricted monomial basis. -/
def boundedPolynomialEquiv :
    (BoundedMonomial I d → R) ≃ₗ[R] MvPolynomial.restrictTotalDegree I R d := by
  let b : Module.Basis (BoundedMonomial I d) R (MvPolynomial.restrictTotalDegree I R d) :=
    MvPolynomial.basisRestrictSupport R {ν : I →₀ ℕ | ν.sum (fun _ e => e) ≤ d}
  exact b.equivFun.symm

/-- The inverse reads the original coefficient at the original bounded monomial. -/
theorem boundedPolynomialEquiv_symm_apply
    (p : MvPolynomial.restrictTotalDegree I R d) (ν : BoundedMonomial I d) :
    (boundedPolynomialEquiv R I d).symm p ν = coeff ν.val p.val := by
  let b : Module.Basis (BoundedMonomial I d) R (MvPolynomial.restrictTotalDegree I R d) :=
    MvPolynomial.basisRestrictSupport R {ν : I →₀ ℕ | ν.sum (fun _ e => e) ≤ d}
  change b.equivFun p ν = _
  rw [Module.Basis.equivFun_apply]
  rfl

/-- Constructing a polynomial and reading any of its prescribed coordinates is exact. -/
theorem boundedPolynomialEquiv_coeff (x : BoundedMonomial I d → R)
    (ν : BoundedMonomial I d) :
    coeff ν.val (boundedPolynomialEquiv R I d x).val = x ν := by
  have h := congrFun ((boundedPolynomialEquiv R I d).symm_apply_apply x) ν
  rw [boundedPolynomialEquiv_symm_apply] at h
  exact h

/-- Coefficients outside the prescribed total degree vanish; no truncation data is assumed. -/
theorem boundedPolynomialEquiv_coeff_outside (x : BoundedMonomial I d → R)
    (ν : I →₀ ℕ) (outside : ¬ ν.sum (fun _ e => e) ≤ d) :
    coeff ν (boundedPolynomialEquiv R I d x).val = 0 := by
  classical
  by_contra nonzero
  exact outside ((boundedPolynomialEquiv R I d x).property
    (MvPolynomial.mem_support_iff.mpr nonzero))

end SHIGURE.PolynomialRealizations
