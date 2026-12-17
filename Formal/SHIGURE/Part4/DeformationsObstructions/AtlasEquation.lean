import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasMap
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalLow

/-! # Local corrections and reidentifications in (12.3) -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Totalization
universe v w t z
variable {I : Type} [LinearOrder I] {X : Type v} {U : I → Set X}
  {K : CochainComplex Ab.{w} ℕ}

namespace Atlas
variable (A : Atlas U K)

/-- Equation (12.3) on the actual intersections of the ordered cover.
The atlas supplies the restrictions of the residual and the internal
differentials. On a triple, faces 2 and 0 represent the pairs ij and jk. -/
theorem equation (b : Cochains (A.row 0) 1) (a : Cochains (A.row 1) 0) (y : K.X 2) :
    A.grid.total.d 1 2 (b,a) = - A.compare.f 2 y ↔
      (∀ s : Simplex I 0, (A.pieces.obj (op (overlap U s))).d 1 2 (a s) =
        - A.cuts 2 (overlap U s) y) ∧
      (∀ s : Simplex I 1, component (A.row 1) s 0 a - component (A.row 1) s 1 a =
        (A.pieces.obj (op (overlap U s))).d 0 1 (b s)) ∧
      (∀ s : Simplex I 2, component (A.row 0) s 2 b + component (A.row 0) s 0 b =
        component (A.row 0) s 1 b) := by
  refine (A.augmentation.equation b a y).trans ?_
  change (act (A.vertical 1) 0 a = - augment (A.cuts 2) y ∧
    delta (A.row 1) 0 a = act (A.vertical 0) 1 b ∧ delta (A.row 0) 1 b = 0) ↔ _
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact funext_iff
  · exact ⟨fun h s => (delta_zero (A.row 1) a s).symm.trans (congrFun h s),
      fun h => funext fun s => (delta_zero (A.row 1) a s).trans (h s)⟩
  · rw [funext_iff]
    exact forall_congr' fun s => by
      change delta (A.row 0) 1 b s = 0 ↔ _
      rw [delta_one,add_comm _ (component (A.row 0) s 2 b),← add_sub_assoc,sub_eq_zero]

end Atlas

end SHIGURE.Cech
