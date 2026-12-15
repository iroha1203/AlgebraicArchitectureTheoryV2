import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdFunctor

/-! # Lifting maps of underlying sets to free algebras (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open MvPolynomial Third
variable {P Q R : CommAlgCat.{u} k}

/-- On every positive stage even a set map acts by substitution.
Only the outer variable labels change, with coefficients fixed in k. -/
def extend (g : P → Q) : (n : ℕ) → stage P (n+1) →ₐ[k] stage Q (n+1)
  | 0 => aeval fun x : P => name Q 0 (g x)
  | n+1 => aeval fun x : stage P (n+1) => name Q (n+1) (extend g n x)

/-- Action on the generators of the first polynomial algebra. -/
theorem extend_zero (g : P → Q) (x : P) :
    extend g 0 (name P 0 x) = name Q 0 (g x) := by
  rw [extend]
  exact aeval_X _ _

/-- Action on the generators of a higher stage. -/
theorem extend_succ (g : P → Q) (n : ℕ) (x : stage P (n+1)) :
    extend g (n+1) (name P (n+1) x) = name Q (n+1) (extend g n x) := by
  rw [extend]
  exact aeval_X _ _

/-- Algebra maps out of a free stage are determined on the names,
including when the target stage comes from a different algebra. -/
theorem name_ext {n : ℕ} {g h : stage P (n+1) →ₐ[k] Q}
    (e : ∀ x, g (name P n x) = h (name P n x)) : g = h :=
  MvPolynomial.algHom_ext e

/-- Substituting twice composes the two underlying functions. -/
theorem extend_comp (g : P → Q) (h : Q → R) (n : ℕ) :
    (extend h n).comp (extend g n) = extend (P := P) (Q := R) (h ∘ g) n := by
  induction n with
  | zero =>
    apply name_ext
    intro x
    rw [AlgHom.comp_apply, extend_zero, extend_zero, extend_zero]
    rfl
  | succ n ih =>
    apply name_ext
    intro x
    rw [AlgHom.comp_apply, extend_succ, extend_succ, extend_succ, ← ih, AlgHom.comp_apply]

/-- The identity leaves every generator fixed. -/
theorem extend_id (P : CommAlgCat.{u} k) (n : ℕ) :
    extend (P := P) (Q := P) id n = AlgHom.id k _ := by
  induction n with
  | zero =>
    apply name_ext
    intro x
    rw [extend_zero]
    rfl
  | succ n ih =>
    apply name_ext
    intro x
    rw [extend_succ, ih]
    rfl

end SHIGURE.Transitivity.Relabel
