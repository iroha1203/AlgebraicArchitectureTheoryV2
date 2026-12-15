import Formal.SHIGURE.Part4.DeformationsObstructions.SupportDegree
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Interaction examples at the end of §12.6

The coefficients range over an arbitrary field. In the three-parameter chart,
coordinates 0 and 1 are μ and δ. Coordinate 2 is ρ at the origin and s at
the translated base point.
-/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u
variable (k : Type u) [Field k]

/-- In §12.6, a positive power of one parameter involves just that parameter. -/
theorem orders_X_pow (d : ℕ) (hd : d ≠ 0) :
    let t := X (0 : Fin 1) (R := k)
    minSupportSize (t ^ d) = 1 ∧ vanishingOrder (t ^ d) = d := by
  intro t
  rw [show t ^ d = monomial (Finsupp.single (0 : Fin 1) d) (1 : k) from X_pow_eq_monomial]
  simpa only [Finsupp.support_single_ne_zero _ hd, Finset.card_singleton,
    Nat.cast_one, Finsupp.degree_single] using
    orders_monomial (Finsupp.single (0 : Fin 1) d) (one_ne_zero' k)

/-- The square and cube in §12.6 have different orders despite equal support sizes. -/
theorem orders_square_cube :
    let t := X (0 : Fin 1) (R := k)
    (minSupportSize (t ^ 2) = 1 ∧ vanishingOrder (t ^ 2) = 2) ∧
      (minSupportSize (t ^ 3) = 1 ∧ vanishingOrder (t ^ 3) = 3) :=
  ⟨orders_X_pow k 2 (by decide), orders_X_pow k 3 (by decide)⟩

/-- Exponent vector of μδ in the three-parameter chart. -/
private def pairExponent : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1

/-- Exponent vector of μδρ or μδs, in the respective coordinates. -/
private def tripleExponent : Fin 3 →₀ ℕ :=
  pairExponent + Finsupp.single 2 1

/-- The third coordinate is absent from the term μδ. -/
private theorem pair_support : pairExponent.support = {0, 1} := by
  rw [pairExponent, Finsupp.support_add_eq] <;>
    simp only [Finsupp.support_single_ne_zero _ (one_ne_zero' ℕ)] <;> decide

/-- Distinct coordinates give two variables and degree two for μδ. -/
private theorem pair_counts :
    pairExponent.support.card = 2 ∧ pairExponent.degree = 2 := by
  constructor
  · rw [pair_support]
    decide
  · rw [pairExponent, map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- The third coordinate increases both counts by one. -/
private theorem triple_counts :
    tripleExponent.support.card = 3 ∧ tripleExponent.degree = 3 := by
  constructor
  · rw [tripleExponent, Finsupp.support_add_eq] <;>
      simp only [pair_support, Finsupp.support_single_ne_zero _ (one_ne_zero' ℕ)] <;> decide
  · rw [tripleExponent, map_add, pair_counts.2, Finsupp.degree_single]

/-- The mixed product μδ in §12.6 gives the same value for both minima. -/
theorem orders_mu_delta :
    let p := X (0 : Fin 3) (R := k) * X 1
    minSupportSize p = 2 ∧ vanishingOrder p = 2 := by
  intro p
  have hp : p = monomial pairExponent 1 := by
    simp only [p, X, monomial_mul, mul_one, pairExponent]
  rw [hp]
  simpa only [pair_counts.1, pair_counts.2, Nat.cast_ofNat] using
    orders_monomial pairExponent (one_ne_zero' k)

/-- At ρ = 0 the minimum comes from μδ, while the full three-variable term
has coefficient −1. In particular it survives in every characteristic. -/
theorem orders_rho_zero :
    let p := X (0 : Fin 3) (R := k) * X 1 * (1 - X 2)
    minSupportSize p = 2 ∧ vanishingOrder p = 2 ∧
      coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) p = -1 := by
  intro p
  have h : pairExponent ≠ tripleExponent := by
    intro he
    exact (show (2 : ℕ) ≠ 3 by decide)
      (pair_counts.2.symm.trans ((congrArg Finsupp.degree he).trans triple_counts.2))
  have hp : p = monomial pairExponent 1 + monomial tripleExponent (-1) := by
    dsimp only [p]
    rw [mul_sub, mul_one, sub_eq_add_neg]
    simp only [mul_one, map_neg, X, monomial_mul, tripleExponent, pairExponent]
  rw [hp]
  have ho := orders_two_monomials h (one_ne_zero' k) (neg_ne_zero.mpr (one_ne_zero' k))
  rw [pair_counts.1, pair_counts.2, triple_counts.1, triple_counts.2,
    inf_eq_left.mpr (ENat.coe_le_coe.mpr (by decide : (2 : ℕ) ≤ 3))] at ho
  refine ⟨ho.1, ho.2, ?_⟩
  change coeff tripleExponent _ = _
  rw [coeff_add, coeff_monomial, coeff_monomial, if_neg h, if_pos rfl, zero_add]

/-- Translation ρ = 1 + s of the very same §12.6 residual, fixing μ and δ. -/
theorem translate_rho_one :
    let μ := X (0 : Fin 3) (R := k)
    let δ := X (1 : Fin 3) (R := k)
    let s := X (2 : Fin 3) (R := k)
    aeval (fun i : Fin 3 => if i = 2 then 1 + s else X i)
      (μ * δ * (1 - X 2)) = -(μ * δ * s) := by
  intro μ δ s
  simp only [μ, δ, map_mul, map_sub, map_one, aeval_X, if_true,
    if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by decide : (1 : Fin 3) ≠ 2),
    sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg]

/-- At the translated base point ρ = 1 only the cubic term remains. -/
theorem orders_rho_one :
    let p := -(X (0 : Fin 3) (R := k) * X 1 * X 2)
    minSupportSize p = 3 ∧ vanishingOrder p = 3 := by
  intro p
  have hp : p = monomial tripleExponent (-1) := by
    simp only [p, X, monomial_mul, mul_one, map_neg, tripleExponent, pairExponent]
  rw [hp]
  simpa only [triple_counts.1, triple_counts.2, Nat.cast_ofNat] using
    orders_monomial tripleExponent (neg_ne_zero.mpr (one_ne_zero' k))

end SHIGURE.PartialChange
