import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientOrigins

/-! # Tests for the sign and the kernel of the connecting map -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

open CountableTower Protocol.Prefix
namespace Test

/-- The diagonal lift of the constant one has zero difference. -/
theorem diagonal_zero : each gap (each diagonal (fun _ => 1)) = 0 :=
  exact_product.apply_apply_eq_zero _

/-- The actual pair of local solutions gives a nonzero class. -/
theorem nonzero : connecting (overlap Protocol.cocycle) ≠ 0 := by
  rw [← descend_apply,← Protocol.marked_class.1]
  intro h
  exact specified_ne (cechIso.injective
    (Coefficient.injective (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))

/-- The two local origins cannot be replaced by any diagonal sequence. -/
theorem not_diagonal : ¬ ∃ x, each diagonal x = pair := by
  rintro ⟨x,h⟩
  have e : Protocol.cocycle = 0 :=
    Subtype.ext (image.symm.trans (h ▸ exact_product.apply_apply_eq_zero x))
  exact nonzero (by rw [e,map_zero,map_zero])

end Test

end SHIGURE.Coefficient
