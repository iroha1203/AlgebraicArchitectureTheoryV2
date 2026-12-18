import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeSquare

/-! # The two signs on the actual absolute basis vectors

Basis tests for the two components of Proposition 13.7(4).
The absolute terms from Appendix C.1 have specified polynomial bases.
Evaluation over the integers distinguishes the two signs.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic KaehlerDifferential
open scoped TensorProduct
open MvPolynomial

namespace Test

/-- The degree minus one basis corresponds to a positive parameter differential. -/
theorem parameter_sign (n : ℕ) : sourceIso.hom (e A n) = dy n :=
  dy.repr_symm_single_one n

/-- The change differential at the same index is negated. -/
theorem change_sign (n : ℕ) : targetIso.hom (e A n) = -dc n :=
  congrArg Neg.neg (dc.repr_symm_single_one n)

/-- This sign can already be detected in the first column over the integers. -/
theorem sign_matters : targetIso.hom (e A 0) ≠ dc 0 := by
  rw [change_sign]
  intro h
  have k := congrArg (fun z => dc.repr z 0) h
  simp only [map_neg,Module.Basis.repr_self,Finsupp.neg_apply,Finsupp.single_eq_same] at k
  have z := congrArg (eval (fun _ => (0 : ℤ)) ∘ eliminate) k
  norm_num at z

end Test

end SHIGURE.Universal
