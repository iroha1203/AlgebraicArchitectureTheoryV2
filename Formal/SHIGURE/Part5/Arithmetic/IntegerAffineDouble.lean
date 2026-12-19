import Formal.SHIGURE.Part5.Arithmetic.IntegerAffine

/-!
# 例16.30　平行移動量を倍にする整数アフィン群の準同型

## Implementation notes

例16.30 の比較は、固定操作を含む各射に作用する。核の整数写像だけでは
反転の像が定まらないため、符号側の恒等写像と組み合わせて
`SemidirectProduct.map` を使う。`SingleObj.mapHom` で同じ準同型を
塔の最上段に作用させると、線形成分への射影との可換性を関手の等式で表せる。
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の指定準同型。整数の二倍と符号の作用との可換性は乗法の交換則から従う。 -/
def double : Aff →* Aff :=
  SemidirectProduct.map (φ₁ := signAction) (φ₂ := signAction)
    (AddMonoidHom.mulLeft (2 : ℤ)).toMultiplicative (MonoidHom.id _) (by
      intro s
      apply MonoidHom.ext
      intro t
      exact congrArg Multiplicative.ofAdd (mul_left_comm 2 (s : ℤ) t.toAdd))

/-- 例16.30 の `double` の計算補題。平行移動量と符号は本文の任意の群元の座標。 -/
theorem double_affine (t : ℤ) (s : ℤˣ) :
    double (affine t s) = affine (2 * t) s := rfl

/-- 例16.30 の比較を操作に適用する関手。合成の保存は `double` の準同型性による。 -/
def doubleFunctor : SingleObj Aff ⥤ SingleObj Aff :=
  SingleObj.mapHom _ _ double

/-- 例16.30 の `doubleFunctor` の射上の計算補題。本文の任意の平行移動量と符号を取る。 -/
theorem doubleFunctor_map (t : ℤ) (s : ℤˣ) :
    doubleFunctor.map (show point ⟶ point from affine t s) = affine (2 * t) s :=
  double_affine t s

/-- 例16.30 の塔の比較。符号側を恒等写像とした `double` から追加の仮定なしに従う。 -/
theorem double_linear : doubleFunctor ⋙ linear = linear := rfl

end SHIGURE.Ariadne.IntegerAffine
