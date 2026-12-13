import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearStateComposition
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Natural all-sort changes of finite-free bases

The matrices are invertible, while state changes between different models
remain arbitrary. Every basis map is evaluated on all coefficient algebras.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {σ : Type u} {m : σ → ℕ}

/-- An independent invertible basis matrix at every sort, including rank zero. -/
abbrev PolynomialBasisFamily (R : Type u) [CommRing R] {σ : Type u} (m : σ → ℕ) :=
  ∀ s, Matrix.GeneralLinearGroup (Fin (m s)) R

namespace PolynomialBasisFamily

/-- Read each original matrix as a state-matrix family. -/
def matrices (G : PolynomialBasisFamily R m) : StateMatrices R id m m :=
  fun s => (G s : Matrix (Fin (m s)) (Fin (m s)) R)

/-- Extend the independent basis matrices naturally to every coefficient algebra. -/
def natural (G : PolynomialBasisFamily R m) : NaturalLinearStateFamily R id m m :=
  G.matrices.toNatural

/-- The extracted matrices are exactly the chosen basis matrices. -/
@[simp] theorem natural_matrices (G : PolynomialBasisFamily R m) :
    G.natural.matrices = G.matrices := StateMatrices.matrices_toNatural _

/-- Proposition 7.9(2) action unit. The matrix identity on each sort induces the neutral natural
family used for both endpoint basis actions. -/
@[simp] theorem natural_one :
    (1 : PolynomialBasisFamily R m).natural = identityLinearStateFamily R m := by
  exact StateMatrices.toNatural_identity

/-- Multiplication of basis matrices is composition on every algebra. -/
theorem natural_mul (G F : PolynomialBasisFamily R m) :
    (G * F).natural = G.natural.comp F.natural := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [natural_matrices, NaturalLinearStateFamily.matrices_comp,
    natural_matrices, natural_matrices]
  rfl

/-- The inverse matrix undoes the original basis map on every actual carrier. -/
@[simp] theorem inverse_apply (G : PolynomialBasisFamily R m)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S) :
    G⁻¹.natural.app S s (G.natural.app S s x) = x := by
  have h : G⁻¹.natural.comp G.natural = identityLinearStateFamily R m := by
    rw [← natural_mul, inv_mul_cancel, natural_one]
  exact congrArg (fun H : NaturalLinearStateFamily R id m m => H.app S s x) h

/-- The original matrix also undoes its inverse on every coefficient algebra. -/
@[simp] theorem apply_inverse (G : PolynomialBasisFamily R m)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S) :
    G.natural.app S s (G⁻¹.natural.app S s x) = x := by
  have h : G.natural.comp G⁻¹.natural = identityLinearStateFamily R m := by
    rw [← natural_mul, mul_inv_cancel, natural_one]
  exact congrArg (fun H : NaturalLinearStateFamily R id m m => H.app S s x) h

/-- The actual native finite-free carrier equivalence represented by a basis matrix. -/
def carrierEquiv (G : PolynomialBasisFamily R m)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) :
    (Fin (m s) → S) ≃ₗ[S] (Fin (m s) → S) where
  toFun := G.natural.app S s
  invFun := G⁻¹.natural.app S s
  left_inv := inverse_apply G S s
  right_inv := apply_inverse G S s
  map_add' := G.natural.app_add S s
  map_smul' := G.natural.app_smul S s

end PolynomialBasisFamily
end SHIGURE.PolynomialRealizations
