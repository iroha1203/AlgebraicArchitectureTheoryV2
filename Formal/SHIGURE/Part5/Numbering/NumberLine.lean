import Formal.SHIGURE.Part5.Numbering.NumberTwoValues

/-!
# 例D.10　アフィン直線への延長と原点での根

## Implementation notes

直線の座標は係数環 `k[X]` の `X`、根変数はその上の多項式の `X` である。
直線への延長を係数だけでなく、補題D.6 の根スキームの引き戻しで確認する。
Laurent 環では座標が単元なので、原点での特殊化は直線の座標環から行う。
重根の厚みを保って二つの特殊化を比較した後、`values` で相異なる根を数える。
この計算には体の標数も代数閉性も使わない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat SHIGURE.FiniteRoot
variable (k : Type u) [Field k]

/-- 例D.10 の基底 U から直線への射。体 k 上で座標を可逆にする。 -/
abbrev puncturedLine : Spec (.of (LaurentPolynomial k)) ⟶ Spec (.of k[X]) :=
  Spec.map (ofHom Polynomial.toLaurent)

/-- 例D.10 の U は直線の開部分スキーム。局所化は Laurent 環の構成から得る。 -/
theorem isOpenImmersion_puncturedLine : IsOpenImmersion (puncturedLine k) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial k) (X : k[X])

/-- 例D.10 の U の像は座標が零でない開集合。局所化の像の公式を用いる。 -/
theorem range_puncturedLine :
    Set.range (puncturedLine k) = (PrimeSpectrum.basicOpen (X : k[X])).carrier :=
  PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k) (X : k[X])

/-- 例D.10 の分裂式の延長を U に制限する係数の公式。 -/
theorem separated_map_toLaurent :
    (separated (X : k[X])).map Polynomial.toLaurent = separated (parameter k) := by
  simp [separated, parameter]

/-- 例D.10 の平方根の式の延長を U に制限する係数の公式。 -/
theorem radical_map_toLaurent :
    (radical (X : k[X])).map Polynomial.toLaurent = radical (parameter k) := by
  simp [radical, parameter]

/-- 例D.10 の二つの制限を支える補題D.6 の API。
係数の等式は各式の `map_toLaurent` 補題で与える。 -/
private theorem line_isPullback {P : Polynomial k[X]} {Q : Polynomial (LaurentPolynomial k)}
    (h : P.map Polynomial.toLaurent = Q) :
    IsPullback (Spec.map (ofHom (AdjoinRoot.map Polynomial.toLaurent P Q h.symm.dvd)))
      (projection Q) (projection P) (puncturedLine k) := by
  subst Q
  exact isPullback_spec_map P Polynomial.toLaurent

/-- 例D.10 の分裂式の直線上の根スキームを U に引き戻すと、元の被覆を得る。 -/
theorem separated_line_isPullback :
    IsPullback (Spec.map (ofHom (AdjoinRoot.map Polynomial.toLaurent
      (separated (X : k[X])) (separated (parameter k)) (separated_map_toLaurent k).symm.dvd)))
      (projection (separated (parameter k))) (projection (separated (X : k[X])))
      (puncturedLine k) :=
  line_isPullback k (separated_map_toLaurent k)

/-- 例D.10 の平方根の式の直線上の根スキームを U に引き戻すと、元の被覆を得る。 -/
theorem radical_line_isPullback :
    IsPullback (Spec.map (ofHom (AdjoinRoot.map Polynomial.toLaurent
      (radical (X : k[X])) (radical (parameter k)) (radical_map_toLaurent k).symm.dvd)))
      (projection (radical (parameter k))) (projection (radical (X : k[X])))
      (puncturedLine k) :=
  line_isPullback k (radical_map_toLaurent k)

variable {k} {Ω : Type u} [Field Ω] (b : k[X] →+* Ω) (hb : b X = 0)

/-- 例D.10 の原点は任意の拡大体上で実現できる。係数の埋め込み f を零での評価に延ばす。 -/
theorem exists_origin (f : k →+* Ω) :
    ∃ b : k[X] →+* Ω, b.comp C = f ∧ b X = 0 := by
  refine ⟨eval₂RingHom f 0, RingHom.ext fun a => ?_, ?_⟩
  · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
  · rw [coe_eval₂RingHom, eval₂_X]

include hb in
/-- 例D.10 の原点を表す係数写像 b で、二つの延長は同じ二重根の式になる。 -/
theorem map_at_origin :
    (separated (X : k[X])).map b = X ^ 2 ∧ (radical (X : k[X])).map b = X ^ 2 := by
  simp [separated, radical, hb, pow_two]

include hb in
/-- 例D.10 の原点での相異なる根。座標が零になる任意の体値点で両方とも零のみ。 -/
theorem values_at_origin :
    values (separated (X : k[X])) b = {0} ∧ values (radical (X : k[X])) b = {0} := by
  obtain ⟨hs, hr⟩ := map_at_origin b hb
  constructor <;> ext v <;> simp [mem_values, hs, hr]

/-- 例D.10 の原点での根集合からファイバーの点数を得る API。
一元性は `values_at_origin` で示し、点は `affinePoints` で同定する。 -/
private theorem card_fiber_of_values_zero (P : Polynomial k[X]) (h : values P b = {0}) :
    Nat.card (Fiber (Spec.map (ofHom b)) (projection P)) = 1 := by
  rw [card_fiber_eq_ncard_values, h, Set.ncard_singleton]

include hb in
/-- 例D.10 の両方の延長のファイバーは原点上の任意の幾何点で一点になる。
体値点 b の条件は直線の座標が零であることだけである。 -/
theorem card_fiber_at_origin :
    Nat.card (Fiber (Spec.map (ofHom b)) (projection (separated (X : k[X])))) = 1 ∧
    Nat.card (Fiber (Spec.map (ofHom b)) (projection (radical (X : k[X])))) = 1 :=
  ⟨card_fiber_of_values_zero b _ (values_at_origin b hb).1,
   card_fiber_of_values_zero b _ (values_at_origin b hb).2⟩

end SHIGURE.Diagnostic.Numbering
