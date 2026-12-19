import Formal.SHIGURE.Part5.Diagnostics.ConeSequence
import Formal.SHIGURE.Part5.Diagnostics.TriangleCohomology
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# 第16章 §16.2　三角形の比較を写像錐から読み出す

## Implementation notes

命題16.2 の恒等比較と零写像について、錐の微分から一次の成分を読み出す。
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Preadditive HomologicalComplex CochainComplex
noncomputable section
namespace SHIGURE.Diagnostic.Cone
variable {C : Type*} [Category* C] [Abelian C]
  {D E : CochainComplex C ℤ} (F : D ⟶ E)

/-- §16.2 の写像錐の微分からシフトの成分を通して元の比較を取り出す。 -/
def cross (i : ℤ) : D.X (i+1) ⟶ E.X (i+1) :=
  (mappingCone.inl F).v (i+1) i (by simp) ≫ (mappingCone F).d i (i+1) ≫
    (mappingCone.snd F).v (i+1) (i+1) (add_zero _)

/-- §16.2 の符号で微分の右上成分は比較の成分に一致する。 -/
theorem cross_eq (i : ℤ) : cross F i = F.f (i+1) := by
  rw [cross, mappingCone.d_snd_v F i (i+1) rfl, comp_add, mappingCone.inl_v_fst_v_assoc,
    mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]

open Triangle

/-- §16.2 に構成16.2a の実モデルでの恒等比較を渡す。 -/
def test := input.comparison input ℚ (CellMap.identity cells) id rfl
  (CellMap.compatible_identity _) (CellMap.maps_identity _)

/-- §16.2 の写像錐の短完全列を同じ三角形の複体で得る。 -/
theorem test_short : (sequence test).ShortExact := short test

/-- §16.2 の三角形の恒等比較から得た成分は周期 1 の辺関数を保つ。 -/
theorem test_period : period ℚ (cross test 0 (first ℚ 1)) = 1 := by
  rw [cross_eq, test, Input.comparison_identity]
  exact period_first _ _

/-- §16.2 で同じ複体の零写像は周期 1 の辺関数を保たない。 -/
theorem zero_period : period ℚ
    (cross (0 : input.complex ℚ ⟶ input.complex ℚ) 0 (first ℚ 1)) ≠ 1 := by
  rw [cross_eq]
  change period ℚ 0 ≠ 1
  rw [map_zero]
  exact zero_ne_one

end SHIGURE.Diagnostic.Cone
