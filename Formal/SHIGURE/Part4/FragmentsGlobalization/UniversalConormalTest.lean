import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalBasis

/-! # Tests of the signed classes in the conormal space -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

namespace Test

/-- The equation is read with positive sign and its neighbor contributes nothing. -/
theorem consecutive (i : ℕ) :
    extract i (conormalBasis i + conormalBasis (i+1)) = 1 := by
  simp [basis_apply,extract_class]

/-- The two consecutive classes cannot coalesce modulo the square. -/
theorem separate (i : ℕ) : classAt i ≠ classAt (i+1) := by
  intro h
  have e := congrArg (extract i) h
  simp only [extract_class,if_neg (Nat.succ_ne_self i)] at e
  have q := congrArg (eval (fun _ => (0 : ℤ)) ∘ eliminate) e
  simp at q

end Test

end SHIGURE.Universal
