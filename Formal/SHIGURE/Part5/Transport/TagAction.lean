import Formal.SHIGURE.Part5.Transport.TagChange
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# 例15.13　二つの変更の作用

## Implementation notes

一対象圏の射を二元群で指定する。自己準同型モノイドでは積の順と圏の合成順が逆になる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Tag

open Multiplicative

/-- 例15.13 の一対象圏の射。 -/
abbrev Changes := Multiplicative (ZMod 2)

/-- 例15.13 の二つの変更は単位と非自明元で尽くされる。 -/
theorem cases_changes (x : Changes) : x = 1 ∨ x = ofAdd 1 := by
  exact (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x.toAdd

/-- 例15.13 の意味圏への作用。非自明元の平方はタグ交換の二乗と対応する。 -/
def action : Changes →* End model where
  toFun x := if x = 1 then 𝟙 model else h
  map_one' := if_pos rfl
  map_mul' x y := by
    rcases cases_changes x with rfl | rfl <;> rcases cases_changes y with rfl | rfl
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).symm
    · exact h_twice.symm

/-- 例15.13 の二元群から意味圏への関手。 -/
def diagram : SingleObj Changes ⥤ Model theory := SingleObj.functor action

/-- 例15.13 の一対象の像は指定モデル。 -/
theorem diagram_obj (j : SingleObj Changes) : diagram.obj j = model := rfl

/-- 例15.13 の非自明元が指定変更として作用する。 -/
theorem diagram_change :
    diagram.map (SingleObj.toEnd Changes (ofAdd 1)) = h := rfl

end SHIGURE.Transport.Tag
