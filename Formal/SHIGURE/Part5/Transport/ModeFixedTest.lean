import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates
import Formal.SHIGURE.Part5.Transport.ModeIntegerTest

/-!
# 定理14.5　元の担体の射を固定する検査

## Implementation notes

整数モデルの量の出力加群を追加で固定する。零線形写像は指定事実を
運べるが、この加群の恒等性に反する。符号反転は二元体では恒等に見えるため、
元の加群と係数を変えた後の点を区別する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 元の整数加群へ送る関手。 -/
def originalCarrier : Row.Carrier models (ModuleCat.{0} ℤ) where
  read _ := {
    obj := fun A => A.obj.carrier ()
    map := fun f => ModuleCat.ofHom (f.hom.onSort ())
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  square _ := rfl

/-- 量の出力加群を固定して入力 1 を観測する対象。 -/
def atOne : row.Fixed originalCarrier (ModuleCat.of ℤ ℤ) := ⟨reading,rfl⟩

/-- 同じ加群を固定して入力 0 を観測する対象。 -/
def atZero : row.Fixed originalCarrier (ModuleCat.of ℤ ℤ) := ⟨zeroReading,rfl⟩

/-- 恒等射を許し、実際のゼロ写像による変更を排除する。 -/
theorem carrier_test :
    (𝟙 atOne : atOne ⟶ atOne).val = 𝟙 reading ∧ ¬ ∃ f : atOne ⟶ atZero, f.val = zeroMap := by
  refine ⟨rfl,?_⟩
  rintro ⟨f,h⟩
  have e := row.identity_on_carrier originalCarrier f
  rw [h] at e
  exact Int.one_ne_zero (congrArg (fun k : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => k (1 : ℤ)) e.symm)

/-- 二元体で見た恒等性から元の加群での恒等性を復元できない。 -/
theorem sign_test :
    (∀ z : ZMod 2, -z = z) ∧
    -(𝟙 (ModuleCat.of ℤ ℤ)) ≠ 𝟙 (ModuleCat.of ℤ ℤ) := by
  refine ⟨by decide,fun h => ?_⟩
  have e := congrArg (fun k : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => k (1 : ℤ)) h
  exact (by decide : (-1 : ℤ) ≠ 1) e

end SHIGURE.Transport.Exact.Integer
