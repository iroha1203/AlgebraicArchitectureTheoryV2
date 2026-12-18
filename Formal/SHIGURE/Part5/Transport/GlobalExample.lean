import Formal.SHIGURE.Part5.Transport.GlobalFrame
import Formal.SHIGURE.Part5.Transport.ModeFixedTest
import Mathlib.CategoryTheory.Products.Basic

/-!
# 構成14.4　一成分での検査には現れない変更

## Implementation notes

整数の量をもつモデルを二成分に置く。指定する値の射は第一成分の写像を
両方で使う。第二成分に零写像を使う実現射は第一成分の検査だけを通る。
-/

open CategoryTheory Opposite
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 整数量のモデルの二成分からその値加群を得る。 -/
abbrev both := (originalCarrier.read index).prod (originalCarrier.read index)

/-- 第一成分だけを読むテスト。 -/
abbrev first := CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)

/-- 両方で同じ値写像を指定する。 -/
abbrev repeated := CategoryTheory.Functor.diag (ModuleCat.{0} ℤ)

/-- 第一成分では実際の表示も指定する表示も一致する。 -/
def agreement : both ⋙ first ≅ ((both ⋙ first) ⋙ repeated) ⋙ first :=
  Iso.refl _

/-- 両成分とも整数の同じ量を用いる。 -/
def twin : Framed (both ⋙ first) both repeated first agreement :=
  ⟨(model,model),Iso.refl _,rfl⟩

/-- 第一の量をそのままにして、第二の量を零線形写像で送る。 -/
def hidden : twin.obj ⟶ twin.obj := CategoryTheory.Prod.mkHom (𝟙 model) zeroModel

/-- 第一成分の検査で恒等射と同じでも、第二成分で指定値写像に反する。 -/
theorem hidden_test :
    (𝟙 twin : twin ⟶ twin).arrow = 𝟙 twin.obj ∧
    first.map (both.map hidden) = 𝟙 _ ∧
    ¬ ∃ f : twin ⟶ twin, f.arrow = hidden := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨f,h⟩
  have e := f.square
  rw [h] at e
  have w := congrArg (fun g : both.obj twin.obj ⟶ both.obj twin.obj => g.2 (1 : ℤ)) e
  exact Int.one_ne_zero w.symm

end SHIGURE.Transport.Exact.Integer
