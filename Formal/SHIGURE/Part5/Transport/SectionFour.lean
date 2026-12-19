import Formal.SHIGURE.Part5.Transport.SectionDefect
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# 第15章 §15.5　四元群から二元群への全射

## Implementation notes

加法群を Multiplicative に移すことで、一般の合成のずれを二元群で直接計算する。代表元を 0 と 1 に選ぶ。
-/

open Multiplicative
noncomputable section
namespace SHIGURE.Transport.Lifting.Four

/-- 第15章 §15.5 の自然な剰余準同型。 -/
def reduce : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- 第15章 §15.5 の具体的な射影は全射である。 -/
theorem onto : Function.Surjective reduce := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) y.toAdd
  exact ⟨ofAdd x, congrArg ofAdd hx⟩

/-- 第15章 §15.5 の集合としての切断。 -/
def choose : (extension reduce onto).Section where
  toFun y := ofAdd (y.toAdd.val : ZMod 4)
  rightInverse_rightHom := by
    intro y
    change reduce (ofAdd (y.toAdd.val : ZMod 4)) = y
    exact congrArg ofAdd (by
      change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (y.toAdd.val : ZMod 4) = y.toAdd
      rw [map_natCast, ZMod.natCast_zmod_val])

/-- 第15章 §15.5 の単位の規格化。 -/
theorem choose_one : choose 1 = 1 := rfl

/-- 第15章 §15.5 の正例。単位を含む対のずれは単位になる。 -/
theorem choose_unit (y : Multiplicative (ZMod 2)) : defect choose 1 y = 1 := by
  apply Subtype.ext
  rw [defect_val, choose_one, one_mul, one_mul, mul_inv_cancel]
  rfl

/-- 第15章 §15.5 の反例。二元群の非自明な元同士でずれは四元群の 2 となる。 -/
theorem choose_square :
    (defect choose (ofAdd 1) (ofAdd 1)).val = ofAdd 2 := by
  rw [defect_val]
  rfl

/-- 第15章 §15.5 のずれが自明でないことを確認する。 -/
theorem choose_failure : defect choose (ofAdd 1) (ofAdd 1) ≠ 1 := by
  intro h
  have e := congrArg Subtype.val h
  rw [choose_square] at e
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg toAdd e)

end SHIGURE.Transport.Lifting.Four
