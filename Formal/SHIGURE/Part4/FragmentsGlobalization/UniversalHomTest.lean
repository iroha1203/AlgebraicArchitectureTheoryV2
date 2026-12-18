import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomBase

/-! # Tests of the Hom differential and its representative

Proposition 13.7(4). These coefficient tests use the actual doubling relation and
the prescribed sequence to distinguish the signs at the origin.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic CochainComplex HomComplex
namespace ProductHom

open CountableTower

/-- The signed calculation on the constant sequence gives minus one. -/
theorem signed (n : ℕ) :
    relations ℤ ((dual ℤ).d 0 1 ((changes ℤ).symm (fun _ => 1))) n = -1 := by
  rw [differential,AddEquiv.apply_symm_apply,Exhaustion.Equations.Protocol.equation]
  decide

/-- A sign reversal would change the first coordinate of the residual. -/
theorem positive :
    relations ℤ (comparison.hom.f 1 (representative alternating)) 0 ≠ -1 := by
  rw [comparison_apply,cochain_apply]
  decide

end ProductHom

end SHIGURE.Universal
