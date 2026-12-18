import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalVariables

/-! # The inverse substitutions on two countable alphabets -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- Substitution on the old parameters is the original inclusion. -/
theorem old_parameters : rewriteOut.comp newParameters.toRingHom = C := by
  apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
  intro n
  change rewriteOut (newParameters (X n)) = _
  rw [newParameters_X,map_add,rewriteOut_X,rewriteOut_C]
  change f n + oldChanges (X n - 2 * X (n+1)) = C (y n)
  rw [map_sub,map_mul,map_ofNat,oldChanges_X,oldChanges_X,f_eq]
  abel

/-- The full coordinate change, including the inverse on coefficients. -/
def adapted : P ≃+* Q :=
  RingEquiv.ofRingHom rewriteIn rewriteOut
    (by
      apply MvPolynomial.ringHom_ext
      · have e : rewriteIn.comp oldChanges.toRingHom = C := by
          apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
          intro n
          change rewriteIn (oldChanges (X n)) = _
          rw [oldChanges_X,rewrite_X]
        intro p
        rw [RingHom.comp_apply,rewriteOut_C]
        exact DFunLike.congr_fun e p
      · intro n
        rw [RingHom.comp_apply,rewriteOut_X,rewrite_f]
        rfl)
    (by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply,rewrite_C]
        exact DFunLike.congr_fun old_parameters p
      · intro n
        rw [RingHom.comp_apply,rewrite_X,rewriteOut_C]
        exact oldChanges_X n)

end SHIGURE.Universal
