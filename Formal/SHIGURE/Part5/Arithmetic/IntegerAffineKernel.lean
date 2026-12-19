import Formal.SHIGURE.Part5.Arithmetic.IntegerAffine

/-!
# 例16.30　線形成分への射影の核

## Implementation notes

例16.30 の整数係数を保つため、体上のアフィン同値を使う定理11.13 の構成に代えて、
半直積の第一成分から平行移動量を読む。第二成分が単位元であることは
設定11.1 の縦自己同型の条件から従う。これにより、塔の核全体に整数座標が入る。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の塔の縦自己同型から、半直積の整数座標を取り出す。 -/
def vector (a : Vertical linear point) : ℤ :=
  (show Aff from arrow a).left.toAdd

/-- 例16.30 の任意の整数平行移動について、`vector` は元の移動量を返す。 -/
theorem vector_translate (t : ℤ) : vector (translate t) = t := rfl

/-- 例16.30 の核の元を `vector` から復元する。線形成分の条件は `map_arrow` で得る。 -/
theorem translate_vector (a : Vertical linear point) : translate (vector a) = a := by
  apply arrow_injective
  exact SemidirectProduct.ext rfl (map_arrow a).symm

/-- 例16.30 の核と整数加法群の同型。積の保存は半直積への標準包含から従う。 -/
def kernel : Multiplicative ℤ ≃* Vertical linear point where
  toFun x := translate x.toAdd
  invFun a := Multiplicative.ofAdd (vector a)
  left_inv x := congrArg Multiplicative.ofAdd (vector_translate x.toAdd)
  right_inv := translate_vector
  map_mul' x y := by
    apply arrow_injective
    exact map_mul (SemidirectProduct.inl (φ := signAction)) x y

/-- 例16.30 の整数座標に対する `kernel` の像は、塔の平行移動そのものである。 -/
theorem kernel_apply (x : Multiplicative ℤ) : kernel x = translate x.toAdd := rfl

/-- 例16.30 の塔で設定11.1 が求める核の可換性を、同型 `kernel` から導く。 -/
theorem comm : IsMulCommutative (Vertical linear point) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  apply kernel.symm.injective
  rw [map_mul, map_mul, mul_comm]

end SHIGURE.Ariadne.IntegerAffine
