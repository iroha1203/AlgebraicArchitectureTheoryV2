import Formal.SHIGURE.Part6.RepairObservation.Conservation.TwoConditions
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedZero
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedResidual

/-! # Strict numerical recovery of the specified repair

## Implementation notes

The full endpoint fiber keeps a target reidentification. For strict
output its differential has to vanish. The canonical representative
uses the zero label. Applying Theorem 16.20 to the short complex of
edge corrections gives the corresponding obstruction and residual test.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory Recovery
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2}
  (F : C ⟶ D) (z : C.d 2 3 δ = 0) (k : Object D (F.f 2 δ))
open SHIGURE.Diagnostic

/-- The strict numerical obstruction is the class of the marked pair
from Theorem 16.20 on the actual edge comparison. -/
def strictClass :=
  Specified.obstruction (map F) (signed z) k.value (compatible F z k)

/-- The numerical obstruction tests both simultaneous equalities. -/
theorem strict_zero_iff : strictClass F z k = 0 ↔ Nonempty (Exact F k) :=
  (Specified.obstruction_eq_zero_iff (map F) (signed z) k.value (compatible F z k)
    (Three.isZero_X (short D) (-1) (by decide) (by decide) (by decide))).trans
      (exactSolutions F z k).nonempty_congr.symm

/-- With an ordinary repair in hand the residual of Theorem 16.20
tests precisely the same pair of equations. -/
theorem residual_iff (a : Object C δ) :
    Specified.residual (map F) (signed z) k.value (compatible F z k) a.value
      ((differential a.value).trans a.law) = 0 ↔ Nonempty (Exact F k) :=
  (Specified.residual_eq_zero_iff _ _ _ _ _ _).trans (strict_zero_iff F z k)

/-- Inside the endpoint fiber equality of numerical outputs means
that the retained target label changes no edge coordinate. -/
theorem pair_exact_iff (w : Pairs F k) :
    F.f 1 w.val.2 = k.value ↔ D.d 0 1 w.val.1 = 0 := by
  have e := w.property.2
  constructor
  · intro h
    exact add_left_cancel (e.symm.trans (h.symm.trans (add_zero _).symm))
  · intro h
    exact ((congrArg (F.f 1 w.val.2 + ·) h).trans (add_zero _)).symm.trans e.symm

/-- The zero-label slice of the full pair output has exactly one entry
for each numerical solution. -/
def exactPairs : Exact F k ≃ {w : Pairs F k // w.val.1 = 0} where
  toFun a := ⟨⟨(0, a.val), a.property.1, by
    change k.value = F.f 1 a.val + D.d 0 1 0
    rw [map_zero, add_zero, a.property.2]⟩, rfl⟩
  invFun w := ⟨w.val.val.2, w.val.property.1,
    (pair_exact_iff F k w.val).mpr (by rw [w.property, map_zero])⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Subtype.ext (Prod.ext w.property.symm rfl))

/-- The numerical section retains the exact correction, with the identity comparison. -/
theorem exactPairs_apply (a : Exact F k) : (exactPairs F k a).val.val = (0,a.val) := rfl

end SHIGURE.Ariadne.Conservation.Target
