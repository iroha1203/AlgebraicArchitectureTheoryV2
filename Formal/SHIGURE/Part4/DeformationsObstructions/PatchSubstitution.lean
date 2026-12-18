import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSplit

/-! # Substitution of the free variables in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

/-- Fix the independent coordinates and leave precisely n indeterminates. -/
def specialize (B : Type u) [CommRing B] [Algebra B R] (e : (Fin n ⊕ U) ≃ V)
    (t : U → R) : MvPolynomial V B →ₐ[B] MvPolynomial (Fin n) R :=
  aeval (assemble e (C ∘ t) X)

/-- Free variables become constants. -/
theorem free_X (t : U → R) (i : U) :
    specialize B e t (X (e (.inr i))) = C (t i) := by
  rw [specialize,aeval_X]
  exact congrFun (free_assemble e (C ∘ t) X) i

/-- The selected variables become the indeterminates of the square system. -/
theorem dependent_X (t : U → R) (i : Fin n) :
    specialize B e t (X (e (.inl i))) = X i := by
  rw [specialize,aeval_X]
  exact congrFun (dependent_assemble e (C ∘ t) X) i

/-- Scalars do not depend on any of the remaining coordinates. -/
theorem scalar (t : U → R) (b : B) :
    specialize B e t (C b) = C (algebraMap B R b) := by
  rw [specialize,aeval_C]
  rfl

end SHIGURE.SmoothPatch
