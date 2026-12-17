import Formal.SHIGURE.Part4.DeformationsObstructions.TotalMap

/-! # Reading the single total equation in (12.3) -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- In degree two a global right hand side is supported only at cover degree zero. -/
theorem face (y : K.X 2) :
    E.comparison.f 2 y =
      ((0 : B.X 2 0),(0 : B.X 1 1),E.restrict 2 y) := rfl

/-- The three equations for the corrected edges, the overlap comparisons,
and their composition, with the unmodified right hand side on faces. -/
theorem equation (b : B.X 1 0) (a : B.X 0 1) (y : K.X 2) :
    B.total.d 1 2 (b,a) = - E.comparison.f 2 y ↔
      B.v 0 1 a = - E.restrict 2 y ∧ B.h 0 1 a = B.v 1 0 b ∧ B.h 1 0 b = 0 := by
  rw [B.total_d,← map_neg]
  change B.diff 1 0 (b,a) = E.comparison.f 2 (-y) ↔ _
  rw [B.diff_one,E.face,map_neg]
  change (B.h 1 0 b,B.h 0 1 a - B.v 1 0 b,B.v 0 1 a) =
    ((0 : B.X 2 0),(0 : B.X 1 1),-E.restrict 2 y) ↔ _
  simp only [Prod.mk.injEq,sub_eq_zero]
  exact ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1⟩⟩

end Augmentation

end SHIGURE.Totalization
