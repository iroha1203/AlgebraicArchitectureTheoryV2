import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSubstitution

/-! # Partial derivatives after fixing the free coordinates in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w
open MvPolynomial
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (e : (Fin n ⊕ U) ≃ V) {R : Type w} [CommRing R] [Algebra B R]

/-- For the coordinate split of Theorem 12.21 and any free values in the test
algebra, `specialize` preserves the entries of the dependent Jacobian. -/
theorem derivative (t : U → R) (j : Fin n) (p : MvPolynomial V B) :
    pderiv j (specialize B e t p) = specialize B e t (pderiv (e (.inl j)) p) := by
  have he := pderiv_rename e.symm.injective (e (.inl j)) p
  rw [e.symm_apply_apply] at he
  have h := aeval_sumElim_pderiv_inl (rename e.symm p) t j
  simp only [he, aeval_rename] at h
  exact h.symm

end SHIGURE.SmoothPatch
