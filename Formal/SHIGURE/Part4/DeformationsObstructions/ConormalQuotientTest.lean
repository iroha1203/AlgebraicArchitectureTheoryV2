import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalKernel

/-! # The two projections for the residual two modulo four -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t


namespace Test

/-- On a trivial site, membership in each stable family is already local. -/
theorem local_bot (A : Ideals ring) : A.Local ⊥ := by
  intro X x h
  have e := (A.close_iff ⊥ x).mpr h
  rwa [A.close_bot] at e

/-- In (12.6) the residual dies in the quotient by the generated ideal. -/
theorem projected :
    ((two.generated ⊥).project ⊥).app point (2 : ZMod 4) = 0 :=
  ((two.generated ⊥).project_zero ⊥ (local_bot _) _).mpr detected.1

/-- The very same section survives in the first thickening. -/
theorem retained :
    (((two.generated ⊥).square ⊥).project ⊥).app point (2 : ZMod 4) ≠ 0 := by
  intro h
  have e := (((two.generated ⊥).square ⊥).project_zero ⊥ (local_bot _) _).mp h
  rw [killed,Ideal.mem_bot] at e
  exact detected.2 e

end Test

end SHIGURE.Conormal
