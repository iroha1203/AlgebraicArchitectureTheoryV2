import Formal.SHIGURE.Part5.Numbering.NumberValuation
import Mathlib.Data.Set.Card

/-!
# 例D.10　Laurent 多項式環上の相異なる根と幾何ファイバー

## Implementation notes

根代数の階数は重複度を数える。命題D.9 の作用の対象は相異なる根なので、
`affinePoints` で射を補題D.6 の `values` に移して点を数える。
平方根の存在にだけ幾何点の代数閉性を使う。二つの符号の区別は基底の体 k の
標数で決まり、診断係数環の選択には依存しない。
-/

open AlgebraicGeometry Polynomial CommRingCat SHIGURE.FiniteRoot

universe u
namespace SHIGURE.Diagnostic.Numbering

variable {A k Ω : Type u} [CommRing A] [Field k] [Field Ω]

/-- 例D.10 の点数を補題D.6 の根集合で計算する API。直線上の原点にも使えるように、
任意のアフィン基底と体値点で `affinePoints` を適用する。 -/
theorem card_fiber_eq_ncard_values (P : A[X]) (b : A →+* Ω) :
    Nat.card (Fiber (Spec.map (ofHom b)) (projection P)) = (values P b).ncard := by
  have e : Fiber (Spec.map (ofHom b)) (projection P) ≃ ↥(values P b) :=
    (affinePoints P b _ rfl).trans
      (Equiv.subtypeEquiv (Equiv.refl _) fun v => by rw [mem_values, eval_map]; rfl)
  exact Nat.card_congr e

variable (b : LaurentPolynomial k →+* Ω)

/-- 例D.10 の分裂式の根。任意の体値点 b で二つの大域的な値を特殊化する。 -/
theorem values_separated :
    values (separated (parameter k)) b = {0, b (parameter k)} := by
  ext v
  rw [mem_values, eval_map, separated_eval₂, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- 例D.10 の平方根の式の根。幾何点では代数閉性から得る任意の平方根 w を使い、
二つの符号で全ての値を表す。 -/
theorem values_radical {w : Ω} (hw : w ^ 2 = b (parameter k)) :
    values (radical (parameter k)) b = {w, -w} := by
  ext v
  rw [mem_values, eval_map, radical_eval₂, ← hw, sq_eq_sq_iff_eq_or_eq_neg,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- 例D.10 の平方根の二つの符号は異なる。本文の標数条件を係数写像で Ω に移し、
平方根が零でないことは Laurent 座標の可逆性から得る。 -/
theorem radical_ne_neg (h2 : (2 : k) ≠ 0) {w : Ω} (hw : w ^ 2 = b (parameter k)) :
    w ≠ -w := by
  have ht : (2 : Ω) ≠ 0 := by
    simpa only [map_ofNat] using
      ((isUnit_iff_ne_zero.mpr h2).map (b.comp LaurentPolynomial.C)).ne_zero
  have hw₀ : w ≠ 0 := by
    intro h
    exact ((parameter_unit k).map b).ne_zero (by rw [← hw, h, zero_pow two_ne_zero])
  rw [ne_eq, eq_neg_iff_add_eq_zero, ← two_mul]
  exact mul_ne_zero ht hw₀

/-- 例D.10 の分裂式は任意の体値点上で二点を持つ。Laurent 座標の可逆性だけで
零との区別がつくので幾何標数 2 も含む。 -/
theorem card_fiber_separated :
    Nat.card (Fiber (Spec.map (ofHom b)) (projection (separated (parameter k)))) = 2 := by
  rw [card_fiber_eq_ncard_values, values_separated]
  exact Set.ncard_pair ((parameter_unit k).map b).ne_zero.symm

variable [IsAlgClosed Ω]

/-- 例D.10 の平方根の式は幾何標数が 2 以外なら各幾何点で二点を持つ。
幾何点の代数閉性により平方根を得る。 -/
theorem card_fiber_radical (h2 : (2 : k) ≠ 0) :
    Nat.card (Fiber (Spec.map (ofHom b)) (projection (radical (parameter k)))) = 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b (parameter k)) zero_lt_two
  rw [card_fiber_eq_ncard_values, values_radical b hw]
  exact Set.ncard_pair (radical_ne_neg b h2 hw)

/-- 例D.10 末尾の幾何標数 2 の場合。幾何点の代数閉性で得た平方根の符号が一致し、
補題D.6 の根集合は一つの値からなる。 -/
theorem existsUnique_radical_of_two_eq_zero (h2 : (2 : k) = 0) :
    ∃! w, w ∈ values (radical (parameter k)) b := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b (parameter k)) zero_lt_two
  have ht : (2 : Ω) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (b.comp LaurentPolynomial.C) h2
  have he : -w = w := by rw [neg_eq_iff_add_eq_zero, ← two_mul, ht, zero_mul]
  refine ⟨w, Set.eq_singleton_iff_unique_mem.mp ?_⟩
  simp [values_radical b hw, he]

/-- 例D.10 末尾の標数 2 の幾何ファイバー。相異なる根の一意性から
命題D.9 の番号付けに使う集合も一点になる。 -/
theorem card_fiber_radical_of_two_eq_zero (h2 : (2 : k) = 0) :
    Nat.card (Fiber (Spec.map (ofHom b)) (projection (radical (parameter k)))) = 1 := by
  obtain ⟨w, hw, he⟩ := existsUnique_radical_of_two_eq_zero b h2
  rw [card_fiber_eq_ncard_values, Set.ncard_eq_one]
  exact ⟨w, Set.eq_singleton_iff_unique_mem.mpr ⟨hw, he⟩⟩

end SHIGURE.Diagnostic.Numbering
