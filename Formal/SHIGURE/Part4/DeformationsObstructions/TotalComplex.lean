import Formal.SHIGURE.Part4.DeformationsObstructions.TotalSquare
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.Grp.Preadditive

/-! # The total cochain complex and its two lowest differentials -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Grid
variable (B : Grid.{w})

/-- The entire total complex, starting in internal degree zero. -/
def total : CochainComplex Ab.{w} ℕ :=
  CochainComplex.of (fun n => B.diag n 0) (fun n => AddCommGrpCat.ofHom (B.diff n 0))
    (fun n => AddCommGrpCat.hom_ext (AddMonoidHom.ext (B.twice n 0)))

/-- The native differential is the signed one constructed on the diagonal. -/
theorem total_d (n : ℕ) : B.total.d n (n+1) = AddCommGrpCat.ofHom (B.diff n 0) :=
  CochainComplex.of_d _ _ _ n

/-- A degree-zero change contributes to both identifications and corrections. -/
theorem diff_zero (q : ℕ) (a : B.X 0 q) :
    B.diff 0 q a = (B.h 0 q a,B.v 0 q a) := by
  change (B.h 0 q a,B.signed 0 q a) = _
  rw [B.signed_zero]

/-- The three terms of (12.3), ordered by decreasing cover degree. -/
theorem diff_one (q : ℕ) (b : B.X 1 q) (a : B.X 0 (q+1)) :
    B.diff 1 q (b,a) =
      (B.h 1 q b,B.h 0 (q+1) a - B.v 1 q b,B.v 0 (q+1) a) := by
  change (B.h 1 q b + 0,(B.signed 1 q b, (0 : B.X 0 (q+2))) +
    (show B.X 1 (q+1) × B.X 0 (q+2) from B.diff 0 (q+1) a)) = _
  rw [B.diff_zero,B.sign,pow_one,neg_one_zsmul,add_zero]
  exact Prod.ext rfl (Prod.ext ((add_comm (-(B.v 1 q b)) (B.h 0 (q+1) a)).trans
    (sub_eq_add_neg _ _).symm) (zero_add _))

end Grid

end SHIGURE.Totalization
