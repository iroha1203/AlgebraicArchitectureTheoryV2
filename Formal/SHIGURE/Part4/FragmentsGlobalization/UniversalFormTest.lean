import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFormMap

/-! # The first two entries of the transitivity map

Column tests for Proposition 13.7(4). The actual integral
polynomial coordinates from the Appendix C.1 comparison distinguish
a nonzero column from a zero map by evaluation at the origin.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra KaehlerDifferential Dyadic MvPolynomial
open scoped TensorProduct

namespace Test

/-- The first coefficient is positive and the next coefficient is negative. -/
theorem form_signs (n : ℕ) :
    dc.repr (formMap (dy n)) n = 1 ∧ dc.repr (formMap (dy n)) (n+1) = -2 := by
  rw [parameter_forms,map_sub,map_smul,Module.Basis.repr_self,Module.Basis.repr_self]
  simp

/-- In particular the first column does not vanish over the universal ring. -/
theorem form_ne : formMap (dy 0) ≠ 0 := by
  intro h
  have e := (form_signs 0).1
  simp only [h,map_zero,Finsupp.zero_apply] at e
  have z := congrArg (eval (fun _ => (0 : ℤ)) ∘ eliminate) e
  simp at z

end Test

end SHIGURE.Universal
