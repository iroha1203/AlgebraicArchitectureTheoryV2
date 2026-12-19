import Formal.SHIGURE.Part5.Arithmetic.Reflection
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# 定理16.29　指定比較の整数核の有限基底

## Implementation notes

定理16.29 の有限自由整数複体について、ブロック写像の始域を構成する二項の
有限整数基底だけを使う。有理数上の基底を分母払いしても整数核全体を生成する
保証がないので、整数上で直積基底に `Submodule.basisOfPid` を適用する。
添字を核の階数で指定し、零階数も同じ有限和で扱う。

直積と部分加群の作用を `block` と一致させるため、単項イデアル整域上で基底を作り、
最後に ℤ に適用する。これにより加法群の整数倍と各項の加群構造から定まる
整数倍の選択に依存しない。ℤ の整域性と単項イデアル性は mathlib が与える。
-/

open CategoryTheory
universe u v
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection

variable {R : Type v} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {C D : CochainComplex (ModuleCat.{u} R) ℤ} (F : C ⟶ D) (n : ℤ)
    {I J : Type*} [Finite I] [Finite J]
    (a : Module.Basis I R (C.X n)) (b : Module.Basis J R (D.X (n-1)))

/-- 定理16.29 の基底対を指定比較 `F` と二項の有限基底 `a, b` から取る。
係数を単項イデアル整域に一般化した構成で、ℤ への適用は `integer_pair_iff_existsUnique`。 -/
def kernelBasis :
    Module.Basis (Fin (Module.finrank R (block F n).ker)) R (block F n).ker := by
  obtain ⟨r, e⟩ := Submodule.basisOfPid (a.prod b) (block F n).ker
  exact e.reindex (finCongr (by simpa only [Fintype.card_fin] using
    (Module.finrank_eq_card_basis e).symm))

include a b in
/-- 定理16.29 の入力二項の有限自由性から `kernelBasis` によって核の有限生成性を得る。 -/
theorem finite_ker_block : Module.Finite R (block F n).ker :=
  Module.Finite.of_basis (kernelBasis F n a b)

/-- 定理16.29 の `kernelBasis` の API。指定比較の核の任意の対を、
二項の有限基底から得た基底対の線形結合として復元する。 -/
theorem kernelBasis_sum_repr (x : (block F n).ker) :
    ∑ j, (kernelBasis F n a b).repr x j • (kernelBasis F n a b j).val = x.val := by
  have h := congrArg (block F n).ker.subtype ((kernelBasis F n a b).sum_repr x)
  simpa only [map_sum, map_smul, Submodule.subtype_apply] using h

/-- 定理16.29 の `obstruction` の API。二項の有限基底から得た
核の座標をそのまま使い、各対の類を基底対の類の有限和で表す。 -/
theorem obstruction_sum_repr (x : (block F n).ker) :
    ∑ j, (kernelBasis F n a b).repr x j • obstruction F n (kernelBasis F n a b j) =
      obstruction F n x := by
  have h := congrArg (obstruction F n) ((kernelBasis F n a b).sum_repr x)
  simpa only [map_sum, map_smul] using h

/-- 定理16.29 の `kernelBasis` の API。指定比較の核の二等式を、
入力の二項の有限基底から得た基底対による展開の一意性で特徴づける。 -/
theorem pair_iff_existsUnique (z : C.X n) (w : D.X (n-1)) :
    (C.d n (n+1)).hom z = 0 ∧ (F.f n).hom z = (D.d (n-1) n).hom w ↔
      ∃! c : _ → R, ∑ j, c j • (kernelBasis F n a b j).val = (z, w) := by
  let e := (kernelBasis F n a b).equivFun
  have hsum (c : Fin (Module.finrank R (block F n).ker) → R) :
      ∑ j, c j • (kernelBasis F n a b j).val = (e.symm c).val := by
    have h := kernelBasis_sum_repr F n a b (e.symm c)
    change ∑ j, e (e.symm c) j • (kernelBasis F n a b j).val = _ at h
    rwa [e.apply_symm_apply] at h
  constructor
  · intro h
    let x : (block F n).ker := ⟨(z, w), (mem_ker_block F n _).mpr h⟩
    refine ⟨e x, kernelBasis_sum_repr F n a b x, ?_⟩
    intro c hc
    rw [hsum] at hc
    exact e.symm.injective ((Subtype.ext hc : e.symm c = x).trans (e.symm_apply_apply x).symm)
  · rintro ⟨c, hc, _⟩
    rw [hsum] at hc
    apply (mem_ker_block F n (z, w)).mp
    rw [← hc]
    exact (e.symm c).property

/-- 定理16.29 の整数核の二等式を満たすことは、指定比較と二項の有限整数基底から
得た `kernelBasis` に関する整数座標が一意に存在することに等しい。 -/
theorem integer_pair_iff_existsUnique
    {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (F : C ⟶ D) (n : ℤ)
    (a : Module.Basis I ℤ (C.X n)) (b : Module.Basis J ℤ (D.X (n-1)))
    (z : C.X n) (w : D.X (n-1)) :
    (C.d n (n+1)).hom z = 0 ∧ (F.f n).hom z = (D.d (n-1) n).hom w ↔
      ∃! c : _ → ℤ, ∑ j, c j • (kernelBasis F n a b j).val = (z, w) := by
  rw [pair_iff_existsUnique F n a b]
  apply existsUnique_congr
  intro c
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact int_smul_eq_zsmul Prod.instModule (c j) (kernelBasis F n a b j).val

end SHIGURE.IntegerRegulator.Reflection
