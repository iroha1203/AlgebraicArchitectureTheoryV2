import Formal.SHIGURE.Part4.HomologicalFoundations.HenselSystems
import Mathlib.RingTheory.Henselian

/-!
# Univariate specialization of Appendix C.9

The lifting property used in C.12 concerns square systems of every finite size.
Substitution of the single variable X 0 transports both evaluation and formal
differentiation to size one. This gives the lifting property for all univariate
polynomials and in particular the monic case used by mathlib.
-/

namespace SHIGURE.SimpleRoot

open MvPolynomial IsLocalRing

variable {R : Type*} [CommRing R]

/-- Evaluation in the size-one system of C.12 recovers ordinary evaluation. -/
theorem eval_aeval_X (a : Fin 1 → R) (f : Polynomial R) :
    eval a (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) f) = f.eval (a 0) := by
  have h := Polynomial.aeval_algHom_apply
    (aeval a : MvPolynomial (Fin 1) R →ₐ[R] R) (X 0) f
  rw [aeval_X] at h
  exact h.symm

/-- The sole formal partial derivative in C.12 agrees with the derivative
of the original polynomial, before any choice of evaluation point. -/
theorem pderiv_aeval_X (f : Polynomial R) :
    pderiv 0 (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) f) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) f.derivative := by
  induction f using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, pderiv_C,
      Polynomial.derivative_C, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, pderiv_mul, ih, Polynomial.aeval_X,
      pderiv_X_self, @Polynomial.derivative_mul R _ _ Polynomial.X, Polynomial.derivative_X]
    simp only [map_mul, map_add, map_one, Polynomial.aeval_X]

variable [IsLocalRing R]

/-- For any local ring satisfying the lifting property of C.12, the size-one
Jacobian criterion lifts a simple root even for a nonmonic polynomial. -/
theorem Hensel.exists_isRoot (h : Hensel R) (f : Polynomial R) (a : R)
    (ha : f.eval a ∈ maximalIdeal R) (hu : IsUnit (f.derivative.eval a)) :
    ∃ b : R, f.IsRoot b ∧ b - a ∈ maximalIdeal R := by
  let F := fun _ : Fin 1 => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) f
  let v := fun _ : Fin 1 => a
  have he (i : Fin 1) : value F v i ∈ maximalIdeal R := by
    rw [show value F v i = f.eval a from eval_aeval_X v f]
    exact ha
  have hd : IsUnit (jacobian F v).det := by
    rw [Matrix.det_fin_one, jacobian_apply]
    dsimp only [F]
    rw [pderiv_aeval_X, eval_aeval_X]
    exact hu
  obtain ⟨b, hb, hz⟩ := (hensel_iff R).mp h 1 F v he hd
  refine ⟨b 0, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def, ← eval_aeval_X b f]
    exact congrFun hz 0
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact congrFun hb 0

/-- The multivariate Hensel condition of C.12 implies mathlib's local
Hensel condition by specializing the preceding lift to monic inputs. -/
theorem Hensel.henselianLocalRing (h : Hensel R) : HenselianLocalRing R where
  is_henselian f _ a ha hu := h.exists_isRoot f a ha hu

end SHIGURE.SimpleRoot
