import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalCoefficient

/-! # Both terms of the dual complex at the origin -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero
variable (a : ℕ → ℤ)

/-- Functionals on a free term are arbitrary integer sequences.
No finite support is imposed on their values. -/
def values {M : Type} [AddCommGroup M] [Module A M] (b : Module.Basis ℕ A M) :
    (M →ₗ[A] (E a).Cotangent) ≃+ (ℕ → ℤ) :=
  (b.constr (M' := (E a).Cotangent) A).symm.toAddEquiv.trans
    (AddEquiv.piCongrRight (fun _ => coefficient a))

/-- The identification evaluates the functional on the actual basis. -/
theorem values_apply {M : Type} [AddCommGroup M] [Module A M] (b : Module.Basis ℕ A M)
    (u : M →ₗ[A] (E a).Cotangent) (n : ℕ) :
    values a b u n = coefficient a (u (b n)) := rfl

/-- The sequence of the residual, before forming any quotient. -/
theorem values_residual :
    values a conormalBasis (Extension.Cotangent.map (ambient a)) = a := by
  funext n
  rw [values_apply,basis_apply,coefficient_apply]

end SHIGURE.Universal
