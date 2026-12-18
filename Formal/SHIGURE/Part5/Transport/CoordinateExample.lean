import Formal.SHIGURE.Part5.Transport.CoordinateTensor
import Formal.SHIGURE.Part5.Transport.ModePositiveTest

/-!
# 構成14.4　整数加群の座標と固定係数

## Implementation notes

同じ符号の変更を、自由に座標を選べる場合と係数として固定する場合で比較する。
前者は実際の標準射の後に合成し、後者は整数 1 で反証する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 整数の符号を取り替える線形同型。 -/
def negate : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ ℤ where
  hom := -(𝟙 _)
  inv := -(𝟙 _)
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- 任意の整数の符号を変える担体座標。 -/
def flip : Chart (fun i : Empty => (nomatch i : Unit)) integerQuantity.carrier where
  Y := integerQuantity.carrier
  t _ := negate
  same i := nomatch i
  fixed i := nomatch i

/-- 係数として固定すると同じ符号変更は認められない。 -/
theorem forbidden :
    ¬ ∃ x : Chart (fun _ : Unit => ()) integerQuantity.carrier, HEq (x.t ()) negate := by
  rintro ⟨x,h⟩
  have hv : HEq (x.t ()).hom (𝟙 (ModuleCat.of ℤ ℤ)) := by
    refine (heq_of_eq (x.fixed ())).trans ?_
    exact (show ∀ {A B : ModuleCat.{0} ℤ} (p : A = B), HEq (eqToHom p) (𝟙 A)
      from by intro A B p; cases p; rfl) _
  have hm : HEq (x.t ()).hom negate.hom := by
    have get {A B C : ModuleCat.{0} ℤ} {e : A ≅ B} {d : A ≅ C}
        (he : HEq e d) (hbc : B = C) : HEq e.hom d.hom := by
      cases hbc
      rw [eq_of_heq he]
    exact get h (x.same ()).symm
  exact (by decide : (-1 : ℤ) ≠ 1)
    (congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f (1 : ℤ))
      (eq_of_heq (hm.symm.trans hv)))

/-- 同じテンソル理論と全ての値変更の上の実モデル。 -/
abbrev D := TensorTest.row bases (fun _ => selected (theory.law ())) names (CommAlgCat.of ℤ ℤ)

/-- 元の加群の座標を変えたときの指定付き持ち上げ。 -/
def moved : Evaluation.Change simultaneous sign :=
  D.coordinates simultaneous sign
    (TensorTest.move bases (fun _ => selected (theory.law ())) names (CommAlgCat.of ℤ ℤ)
      (D.canonical simultaneous sign).obj.fiber flip).toCoordinates

/-- 再添字づけ後の担体では整数 1 が実際に −1 に移る。 -/
theorem changed :
    let t := TensorTest.move bases (fun _ => selected (theory.law ())) names (CommAlgCat.of ℤ ℤ)
      (D.canonical simultaneous sign).obj.fiber flip
    t.iso.hom.hom.hom.onSort () (1 : ℤ) = (-1 : ℤ) ∧
      Ariadne.Strong D.projection moved.standard.hom :=
  ⟨rfl,moved.strong⟩

end SHIGURE.Transport.Exact.Integer
