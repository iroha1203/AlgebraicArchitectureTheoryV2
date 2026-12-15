import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Simple roots of finite square polynomial systems (Appendix C.9)

Implementation notes. Equations and variables have the same finite index set.
We use Fin n for the quantifier in the lifting property, to cover all sizes
including zero without a universe parameter on the property. The derivative
is evaluated after formal differentiation over the original ring.
-/

noncomputable section
namespace SHIGURE.SimpleRoot

open MvPolynomial IsLocalRing Matrix
universe u v
variable {R : Type u} [CommRing R] {ι : Type v}

/-- Evaluation of a square system in the coefficient ring (C.12). -/
def value (F : ι → MvPolynomial ι R) (a : ι → R) : ι → R := fun i => eval a (F i)

/-- Jacobian matrix of a square system over the coefficient ring (C.12). -/
def jacobian (F : ι → MvPolynomial ι R) (a : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j => eval a (pderiv j (F i))

/-- Normalize a Jacobian entry in C.12 to an evaluated partial derivative.
The right side contains no Jacobian. -/
@[simp] theorem jacobian_apply (F : ι → MvPolynomial ι R) (a : ι → R) (i j : ι) :
    jacobian F a i j = eval a (pderiv j (F i)) := rfl

variable [IsLocalRing R]

/-- Residual Jacobian evaluated directly at the specified residue vector. -/
def specialJacobian (F : ι → MvPolynomial ι R) (a : ι → ResidueField R) :
    Matrix ι ι (ResidueField R) :=
  Matrix.of fun i j => eval₂ (residue R) a (pderiv j (F i))

/-- Reducing any lift gives the residual Jacobian in C.12. -/
theorem reduce_jacobian (F : ι → MvPolynomial ι R) (a : ι → R) :
    (jacobian F a).map (residue R) = specialJacobian F (residue R ∘ a) :=
  Matrix.ext fun i j => eval₂_comp (residue R) a (pderiv j (F i))

/-- The multivariate Hensel property of Appendix C.9. -/
def Hensel (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n) R) (b : Fin n → ResidueField R),
    (∀ i, eval₂ (residue R) b (F i) = 0) → (specialJacobian F b).det ≠ 0 →
    ∃ a : Fin n → R, residue R ∘ a = b ∧ value F a = 0

variable [Fintype ι] [DecidableEq ι]

/-- C.12, simplicity is precisely invertibility of the determinant at any lift. -/
theorem simple_iff_unit (F : ι → MvPolynomial ι R) (a : ι → R) :
    (specialJacobian F (residue R ∘ a)).det ≠ 0 ↔ IsUnit (jacobian F a).det := by
  rw [← reduce_jacobian, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
  rfl

/-- C.12, the lifting property can equivalently be tested at arbitrary
representatives in the local ring. -/
theorem hensel_iff (R : Type u) [CommRing R] [IsLocalRing R] :
    Hensel R ↔ ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n) R) (a : Fin n → R),
      (∀ i, value F a i ∈ maximalIdeal R) → IsUnit (jacobian F a).det →
      ∃ b, residue R ∘ b = residue R ∘ a ∧ value F b = 0 := by
  constructor
  · intro h n F a ha hu
    apply h n F _ _ ((simple_iff_unit _ _).mpr hu)
    intro i
    rw [← eval₂_comp, residue_eq_zero_iff]
    exact ha i
  · intro h n F b hb hd
    choose a ha using fun i => residue_surjective (b i)
    have e : residue R ∘ a = b := funext ha
    subst b
    apply h n F a _ ((simple_iff_unit _ _).mp hd)
    intro i
    rw [← residue_eq_zero_iff, value, eval₂_comp]
    exact hb i

end SHIGURE.SimpleRoot
