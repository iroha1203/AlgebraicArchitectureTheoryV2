import Formal.SHIGURE.Part5.Transport.Lift
import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# 第15章 §15.5　全射の切断と合成のずれ

## Implementation notes

Mathlib の群拡大を使う。まず任意の全射で核と合成のずれを扱い、定理15.8 の制限準同型に適用できる形にする。
-/

noncomputable section
namespace SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (hπ : Function.Surjective π)

/-- 第15章 §15.5 の短完全列。左端の群は指定された全射の核。 -/
def extension : GroupExtension π.ker G Q where
  inl := π.ker.subtype
  rightHom := π
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype _
  rightHom_surjective := hπ

/-- 第15章 §15.5 の群拡大の射影。 -/
theorem extension_rightHom : (extension π hπ).rightHom = π := rfl

/-- 第15章 §15.5 の核からの包含。 -/
theorem extension_inl : (extension π hπ).inl = π.ker.subtype := rfl

variable {π hπ} (s : (extension π hπ).Section)

/-- 第15章 §15.5 の集合としての切断を元の準同型に戻した式。 -/
theorem section_apply (x : Q) : π (s x) = x := s.rightInverse_rightHom x

/-- 第15章 §15.5 のずれ。切断の右逆性によって核に値を取る。 -/
def defect (x y : Q) : π.ker :=
  ⟨s x * s y * (s (x * y))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, section_apply, section_apply,
      section_apply, mul_inv_cancel]⟩

/-- 第15章 §15.5 のずれを元の群で計算する。 -/
theorem defect_val (x y : Q) : (defect s x y).val = s x * s y * (s (x * y))⁻¹ := rfl

end SHIGURE.Transport.Lifting
