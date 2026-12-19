import Formal.SHIGURE.Part5.Arithmetic.ReflectionImage
import Formal.SHIGURE.Part5.Diagnostics.ConeLong

/-!
# 定理16.29　長完全列の射影像

## Implementation notes

第16章 §16.2 の正の射影をそのまま用いる。対の第一座標の符号を変えても像は同じなので、像は比較射における完全性から同定する。
-/

open CategoryTheory HomologicalComplex
universe u v
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic
variable {R : Type v} [CommRing R] {C D : CochainComplex (ModuleCat.{u} R) ℤ} (F : C ⟶ D) (n : ℤ)

/-- 定理16.29 の射影。次数の等式によりシフトした複体の類を元の複体に戻す。 -/
abbrev projection (m : ℤ) (h : m+1 = n) :=
  (homologyMap (Cone.proj F) m ≫ (Cone.shiftH C m n h).hom).hom

/-- 定理16.29 の射影の像は、対を第一座標の類へ送る写像の像である。 -/
theorem projection_range (m : ℤ) (h : m+1 = n) :
    LinearMap.range (projection F n m h) = LinearMap.range (obstruction F n) := by
  subst n
  rw [range_obstruction]
  obtain ⟨_,he⟩ := Cone.long_exact₃ F m
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp he

/-- 定理16.29 の条件1は錐の長完全列の射影像の消滅と同値。 -/
theorem reflects_iff_projection :
    Reflects F n ↔ LinearMap.range (projection F n (n-1) (sub_add_cancel n 1)) = ⊥ := by
  rw [projection_range, LinearMap.range_eq_bot, reflects_iff_obstruction]

end SHIGURE.IntegerRegulator.Reflection
