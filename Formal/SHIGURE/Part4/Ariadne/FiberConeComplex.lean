import Formal.SHIGURE.Part4.Ariadne.FiberConeData

/-! # The sign cancellation in the integer complex of Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

namespace Cone

/-- Consecutive differentials vanish on every element. -/
theorem twice (C : CochainComplex Ab.{u} ℕ) (i : ℕ) (x : C.X i) :
    C.d (i+1) (i+2) (C.d i (i+1) x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d i (i+1) (i+2)) x

variable (F : C ⟶ D)

/-- The cochain square cancels the two mixed terms. -/
theorem positive_sq (i : ℕ) (x : D.X i × C.X (i+1)) :
    positive F (i+1) (positive F i x) = 0 := by
  apply Prod.ext
  · change D.d (i+1) (i+2) (D.d i (i+1) x.1 + F.f (i+1) x.2) +
      F.f (i+2) (-C.d (i+1) (i+2) x.2) = 0
    rw [map_add, twice, zero_add, square, map_neg, add_neg_cancel]
  · change -C.d (i+2) (i+3) (-C.d (i+1) (i+2) x.2) = 0
    rw [map_neg, twice, neg_zero, neg_zero]

/-- Cancellation in degree minus one. -/
theorem bottom_sq (a : C.X 0) : positive F 0 (bottom F a) = 0 := by
  apply Prod.ext
  · change D.d 0 1 (F.f 0 a) + F.f 1 (-C.d 0 1 a) = 0
    rw [square, map_neg, add_neg_cancel]
  · change -C.d 1 2 (-C.d 0 1 a) = 0
    rw [map_neg, twice C 0, neg_zero, neg_zero]

/-- All squares, including those below degree minus one. -/
theorem sq (i : ℤ) : diff F i ≫ diff F (i+1) = 0 := by
  match i with
  | .ofNat n => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext (positive_sq F n))
  | .negSucc 0 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext (bottom_sq F))
  | .negSucc (n+1) => rw [diff, Limits.zero_comp]

/-- The full mapping cone on a nonnegative cochain map in the convention of §16.2. -/
def complex : CochainComplex Ab.{u} ℤ := CochainComplex.of _ (diff F) (sq F)

/-- Recover the concrete differential at every integer. -/
theorem complex_d (i : ℤ) : (complex F).d i (i+1) = diff F i :=
  CochainComplex.of_d _ _ _ i

end Cone

end SHIGURE.Ariadne.Recovery
