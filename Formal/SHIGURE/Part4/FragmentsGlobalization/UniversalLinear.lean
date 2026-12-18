import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalInverse

/-! # The first coefficients of the changed variables -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- The constant term of the new expression is exactly its quotient value. -/
theorem constant (p : P) : restore (constantCoeff (rewriteIn p)) = Ideal.Quotient.mk I p := by
  rw [← DFunLike.congr_fun restore_substitute p,RingHom.comp_apply]
  suffices constantCoeff.comp rewriteIn = substitute from
    congrArg restore (DFunLike.congr_fun this p)
  apply MvPolynomial.ringHom_ext
  · have h : constantCoeff.comp newParameters.toRingHom = base.toRingHom := by
      apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
      intro n
      change constantCoeff (newParameters (X n)) = base (X n)
      rw [newParameters_X,map_add,constantCoeff_X,constantCoeff_C,zero_add,base_X]
    intro p
    rw [RingHom.comp_apply,rewrite_C,substitute_C]
    exact DFunLike.congr_fun h p
  · intro n
    rw [RingHom.comp_apply,rewrite_X,constantCoeff_C,substitute_X]

/-- Read an actual linear coefficient of the new expression in A. -/
def linear (i : ℕ) : P →+ A where
  toFun p := restore (coeff (Finsupp.single i 1) (rewriteIn p))
  map_zero' := by simp
  map_add' p q := by simp

/-- A single relation contributes the constant coefficient of its multiplier. -/
theorem linear_mul (i j : ℕ) (p : P) :
    linear i (p * f j) = if j = i then Ideal.Quotient.mk I p else 0 := by
  change restore (coeff _ _) = _
  rw [map_mul,rewrite_f,coeff_mul_X']
  by_cases h : j = i
  · subst j
    simp [← constant,constantCoeff_eq]
  · simp [Finsupp.mem_support_iff,h]

end SHIGURE.Universal
