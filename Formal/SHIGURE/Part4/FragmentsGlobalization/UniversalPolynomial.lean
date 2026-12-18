import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalElimination

/-! # The quotient is polynomial over the integers -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- Restore the quotient coordinates from the independent variables. -/
def restore : Changes →ₐ[ℤ] A := aeval c

/-- Restricting the restored variables along the coefficient morphism
is exactly the original algebra structure. -/
theorem restore_base :
    restore.toRingHom.comp base.toRingHom = algebraMap S A := by
  apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
  intro n
  change restore (base (X n)) = algebraMap S A (y n)
  rw [parameter,base_X,map_sub,map_mul,map_ofNat,restore,aeval_X,aeval_X]

/-- Restoring the quotient variables after substitution is the projection. -/
theorem restore_substitute : restore.toRingHom.comp substitute = Ideal.Quotient.mk I := by
  apply MvPolynomial.ringHom_ext
  · intro p
    rw [RingHom.comp_apply,substitute_C]
    exact DFunLike.congr_fun restore_base p
  · intro n
    rw [RingHom.comp_apply,substitute_X]
    exact aeval_X c n

/-- A is a countably generated polynomial algebra over the integers. -/
def polynomial : Changes ≃ₐ[ℤ] A :=
  AlgEquiv.ofAlgHom restore eliminate.toIntAlgHom
    (by
      ext x
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun restore_substitute p)
    (by
      apply MvPolynomial.algHom_ext
      intro n
      change eliminate (restore (X n)) = X n
      rw [restore,aeval_X,eliminate_c])

/-- This isomorphism keeps every change variable. -/
theorem polynomial_X (n : ℕ) : polynomial (X n) = c n := aeval_X c n

end SHIGURE.Universal
