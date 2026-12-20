import Formal.SHIGURE.Part5.Numbering.NumberStandard
import Formal.SHIGURE.Part5.Numbering.NumberValuation

/-!
# 例D.10　分裂する二根と平方根の étale 性

## Implementation notes

二式とも普遍根で導関数を評価して `etale_root_projection` に渡す。
分裂する式では導関数の平方が係数の平方に等しいため、2 で割らずに単元性を示せる。
平方根の式では根の単元性と 2 の単元性を分けて、幾何の標数が必要になる箇所を明示する。
-/

open AlgebraicGeometry Polynomial SHIGURE.FiniteRoot

universe u
namespace SHIGURE.Diagnostic.Numbering

variable {A : Type u} [CommRing A] (a : A)

/-- 例D.10 の分裂する式の微分を普遍根で計算する補題。係数の可逆性は不要。 -/
theorem aeval_derivative_separated :
    aeval (AdjoinRoot.root (separated a)) (separated a).derivative =
      2 * AdjoinRoot.root (separated a) - AdjoinRoot.of (separated a) a := by
  rw [separated, derivative_mul, derivative_X, derivative_X_sub_C, one_mul, mul_one,
    map_add, map_sub, aeval_X, aeval_C, AdjoinRoot.algebraMap_eq]
  ring

/-- 例D.10 の分裂する式の微分の単元性。
`ha` は Laurent 座標の可逆性で、普遍根の関係式から微分の平方を求める。 -/
theorem isUnit_derivative_separated (ha : IsUnit a) :
    IsUnit (aeval (AdjoinRoot.root (separated a)) (separated a).derivative) := by
  let r := AdjoinRoot.root (separated a)
  let c := AdjoinRoot.of (separated a) a
  have hr : r * (r - c) = 0 := by
    simpa only [separated, eval₂_mul, eval₂_X, eval₂_sub, eval₂_C] using
      AdjoinRoot.eval₂_root (separated a)
  have hs : (2 * r - c) ^ 2 = c ^ 2 := by
    calc
      _ = 4 * (r * (r - c)) + c ^ 2 := by ring
      _ = _ := by rw [hr, mul_zero, zero_add]
  rw [aeval_derivative_separated]
  apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 from two_ne_zero)).mp
  rw [hs]
  exact (ha.map (AdjoinRoot.of (separated a))).pow 2

/-- 例D.10 の分裂する式の射影。座標の可逆性だけで命題D.9 の étale 性が従う。 -/
theorem etale_separated (ha : IsUnit a) : Etale (projection (separated a)) :=
  etale_root_projection _ (separated_monic a) (isUnit_derivative_separated a ha)

/-- 例D.10 の平方根の式の微分。普遍根での値を任意の係数環で計算する。 -/
theorem aeval_derivative_radical :
    aeval (AdjoinRoot.root (radical a)) (radical a).derivative =
      2 * AdjoinRoot.root (radical a) := by
  rw [radical, derivative_sub, derivative_C, sub_zero, derivative_X_pow, map_mul, aeval_C,
    aeval_X_pow, Nat.cast_ofNat, map_ofNat, pow_one]

/-- 例D.10 の普遍根の平方は座標の像に等しい。根代数の定義関係だけを使う。 -/
theorem radical_root_sq :
    AdjoinRoot.root (radical a) ^ 2 = AdjoinRoot.of (radical a) a :=
  (radical_eval₂ _ _ _).mp (AdjoinRoot.eval₂_root _)

/-- 例D.10 の座標が単元なら、標数によらず普遍根も単元となる。 -/
theorem radical_root_unit (ha : IsUnit a) : IsUnit (AdjoinRoot.root (radical a)) := by
  apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 from two_ne_zero)).mp
  rw [radical_root_sq]
  exact ha.map _

/-- 例D.10 の微分 2z の単元性。座標の可逆性と、標数条件に由来する 2 の可逆性を使う。 -/
theorem isUnit_derivative_radical (ha : IsUnit a) (h2 : IsUnit (2 : A)) :
    IsUnit (aeval (AdjoinRoot.root (radical a)) (radical a).derivative) := by
  rw [aeval_derivative_radical]
  refine IsUnit.mul ?_ (radical_root_unit a ha)
  simpa only [map_ofNat] using h2.map (AdjoinRoot.of (radical a))

/-- 例D.10 の平方根の式の射影。座標と 2 が可逆な領域で命題D.9 の étale 性を得る。 -/
theorem etale_radical (ha : IsUnit a) (h2 : IsUnit (2 : A)) :
    Etale (projection (radical a)) :=
  etale_root_projection _ (radical_monic a) (isUnit_derivative_radical a ha h2)

variable (k : Type u) [Field k]

/-- 例D.10 の分裂する二根の射影は、体の標数によらず Laurent 基底上で étale。 -/
theorem etale_separated_parameter : Etale (projection (separated (parameter k))) :=
  etale_separated _ (parameter_unit k)

/-- 例D.10 の平方根の射影は Laurent 基底上で étale。
本文の幾何の標数条件 `h2` から係数環での 2 の可逆性を得る。 -/
theorem etale_radical_parameter (h2 : (2 : k) ≠ 0) :
    Etale (projection (radical (parameter k))) := by
  apply etale_radical _ (parameter_unit k)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map LaurentPolynomial.C

end SHIGURE.Diagnostic.Numbering
