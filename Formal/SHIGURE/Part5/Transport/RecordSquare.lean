import Formal.SHIGURE.Part5.Transport.RecordFunctions
import Formal.SHIGURE.Part5.Transport.RecordExample

/-!
# 系14.5a　同じ零線形写像と二つの異なる終域証人

## Implementation notes

証人にはテンソルモデルの担体上の二乗写像を取る。線形性は課さない。
零線形写像の行き先では二乗もその負も比較でき、定数 1 は比較できない。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 整数の量を持つ理論でモデルの唯一の可変加群の台を読む。 -/
def elements : row.Object ⥤ Type where
  obj X := X.data.obj.fiber.obj.carrier ()
  map f := asHom (⇑(f.arrow.map.fiber.hom.onSort ()))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 実現に付随する担体からそれ自身への写像を一つ選ぶ。 -/
abbrev endomaps := Witnesses.functions (Diagram.vertex row.projection (Discrete.mk ()) ⋙ elements)
  (Diagram.vertex row.projection (Discrete.mk ()) ⋙ elements)

/-- 始域に二乗写像を記録する。 -/
def squareSource : endomaps.Elements := ⟨source.fst,fun x : ℤ => x ^ 2⟩

/-- 終域に任意の関数を記録する。 -/
def functionTarget (w : ℤ → ℤ) : endomaps.Elements := ⟨(destination 0).fst,w⟩

/-- 同じ零線形写像は二乗写像とその負の双方へ比較できる。 -/
theorem multiple :
    let u := fun x : ℤ => x ^ 2
    let v := fun x : ℤ => -(x ^ 2)
    u ≠ v ∧ ∃ (f : squareSource ⟶ functionTarget u) (g : squareSource ⟶ functionTarget v),
      f.val = zeroRecord.val ∧ g.val = zeroRecord.val := by
  intro u v
  refine ⟨fun h => ?_,⟨zeroRecord.val,?_⟩,⟨zeroRecord.val,?_⟩,rfl,rfl⟩
  · have bad := congrFun h 1
    change (1 : ℤ) ^ 2 = -(1 ^ 2) at bad
    norm_num at bad
  · intro x
    exact (show (0 : ℤ) = 0 ^ 2 by norm_num)
  · intro x
    exact (show (0 : ℤ) = -(0 ^ 2) by norm_num)

/-- 定数 1 の証人を同じ比較射に付けることはできない。 -/
theorem rejects_constant :
    ¬ ∃ g : squareSource ⟶ functionTarget (fun _ => 1), g.val = zeroRecord.val := by
  rintro ⟨g,h⟩
  have eq := g.property
  rw [h] at eq
  exact Int.one_ne_zero (eq (0 : ℤ)).symm

/-- 二乗写像からの各比較は、同じ符号変更での標準射を一意に経由する。 -/
theorem factor_marked (w : ℤ → ℤ) (h : w 0 = 0) :
    ∃ g : squareSource ⟶ functionTarget w, g.val = zeroRecord.val ∧
      ∃! m : Record.move squareSource (row.standard sign) ⟶ functionTarget w,
        (Record.projection endomaps).map m = zero ∧
        (Record.standard squareSource (row.standard sign)).hom ≫ m = g ∧
        m.val = (squareSource.fst.standard (row.standard sign)).inv ≫ g.val := by
  let g : squareSource ⟶ functionTarget w := ⟨zeroRecord.val,fun _ => h.symm⟩
  exact ⟨g,rfl,Record.factor squareSource (row.standard sign) g zero rfl⟩

end SHIGURE.Transport.Exact.Integer
