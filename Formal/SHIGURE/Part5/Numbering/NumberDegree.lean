import Formal.SHIGURE.Part5.Numbering.NumberQuadratic

/-!
# 例D.10　両二次式の根代数の階数と構造射の全射性

## Implementation notes

直線上で二根が一致する原点も扱うため、階数は補題D.6 の根代数の冪基底で計算する。
零環では多項式の自然数次数が 0 になるので、次数と階数の計算には非自明性を使う。
全射性には定数の剰余から係数環の単射性を示す。これにより整域性を使わず、
命題D.9 末尾の双対数環にも適用できる。
-/

open Polynomial AlgebraicGeometry SHIGURE.FiniteRoot

namespace SHIGURE.Diagnostic.Numbering

variable {A : Type*} [CommRing A] (a : A)

/-- 例D.10 の分裂式の次数。本文の両座標環は体上の非自明な環である。 -/
theorem separated_natDegree [Nontrivial A] : (separated a).natDegree = 2 := by
  rw [separated, monic_X.natDegree_mul (monic_X_sub_C a), natDegree_X, natDegree_X_sub_C]

/-- 例D.10 の平方根の式の次数。係数環の非自明性だけを用い、標数 2 も含む。 -/
theorem radical_natDegree [Nontrivial A] : (radical a).natDegree = 2 :=
  natDegree_X_pow_sub_C

/-- 例D.10 の分裂式の根代数。補題D.6 の有限自由性と非自明な係数環上の次数を使う。 -/
theorem separated_finite_free [Nontrivial A] :
    Module.Finite A (AdjoinRoot (separated a)) ∧ Module.Free A (AdjoinRoot (separated a)) ∧
      Module.finrank A (AdjoinRoot (separated a)) = 2 := by
  obtain ⟨hfin, hfree⟩ := finite_free (separated_monic a)
  exact ⟨hfin, hfree, (AdjoinRoot.powerBasis' (separated_monic a)).finrank.trans
    (separated_natDegree a)⟩

/-- 例D.10 の平方根の式の根代数。非自明な係数環上で重根があっても階数は 2。 -/
theorem radical_finite_free [Nontrivial A] :
    Module.Finite A (AdjoinRoot (radical a)) ∧ Module.Free A (AdjoinRoot (radical a)) ∧
      Module.finrank A (AdjoinRoot (radical a)) = 2 := by
  obtain ⟨hfin, hfree⟩ := finite_free (radical_monic a)
  exact ⟨hfin, hfree, (AdjoinRoot.powerBasis' (radical_monic a)).finrank.trans
    (radical_natDegree a)⟩

/-- 例D.10 の構造射の共通補題。補題D.6 のモニック性と例の正次数から、
定数の剰余が元の定数に等しいことを使って素イデアルを持ち上げる。 -/
private theorem finite_surjective_projection {P : A[X]} (hP : P.Monic)
    (hd : Nontrivial A → 0 < P.natDegree) :
    IsFinite (projection P) ∧ Surjective (projection P) := by
  have hfin : (AdjoinRoot.of P).Finite := RingHom.finite_algebraMap.mpr hP.finite_adjoinRoot
  refine ⟨isFinite_projection hP, ⟨hfin.to_isIntegral.comap_surjective ?_⟩⟩
  intro x y hxy
  nontriviality A
  have hpos := natDegree_pos_iff_degree_pos.mp (hd inferInstance)
  have hC (z : A) : AdjoinRoot.modByMonicHom hP (AdjoinRoot.of P z) = C z :=
    (modByMonic_eq_self_iff hP).mpr (degree_C_le.trans_lt hpos)
  apply C_injective
  rw [← hC x, ← hC y, hxy]

/-- 例D.10 の分裂式の有限全射。任意の係数で成立し、直線上の原点を含む。 -/
theorem separated_finite_surjective :
    IsFinite (projection (separated a)) ∧ Surjective (projection (separated a)) := by
  apply finite_surjective_projection (separated_monic a)
  intro h
  rw [separated_natDegree]
  exact zero_lt_two

/-- 例D.10 の平方根の式の有限全射。任意の係数で成立し、標数 2 も含む。 -/
theorem radical_finite_surjective :
    IsFinite (projection (radical a)) ∧ Surjective (projection (radical a)) := by
  apply finite_surjective_projection (radical_monic a)
  intro h
  rw [radical_natDegree]
  exact zero_lt_two

end SHIGURE.Diagnostic.Numbering
