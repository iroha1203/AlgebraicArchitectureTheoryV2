import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSubstitution

/-! # Evaluating a specialized equation in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

variable {S : Type t} [CommRing S] [Algebra B S]

/-- The specialized variable takes its assigned value, including after
a change of test ring. -/
theorem eval_variable (t : U → R) (g : R →ₐ[B] S) (z : Fin n → S) (i : V) :
    eval₂ g.toRingHom z (specialize B e t (X i)) = assemble e (g ∘ t) z i := by
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    rw [dependent_X,eval₂_X]
    exact (congrFun (dependent_assemble e (g ∘ t) z) j).symm
  | inr j =>
    rw [free_X,eval₂_C]
    exact (congrFun (free_assemble e (g ∘ t) z) j).symm

/-- The square system evaluated at the dependent variables is the
original system evaluated on the full tuple in the test algebra. -/
theorem eval_specialize (t : U → R) (g : R →ₐ[B] S) (z : Fin n → S)
    (p : MvPolynomial V B) :
    eval₂ g.toRingHom z (specialize B e t p) = aeval (assemble e (g ∘ t) z) p := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    rw [scalar,eval₂_C,aeval_C]
    exact g.commutes b
  | add p q hp hq => rw [map_add,eval₂_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,eval₂_mul,hp,eval_variable,map_mul,aeval_X]

end SHIGURE.SmoothPatch
