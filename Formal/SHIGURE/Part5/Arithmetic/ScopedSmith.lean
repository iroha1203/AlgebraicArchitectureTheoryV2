import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.LatticeBasis

/-!
# 構成16.28　整数基本変形による核の基底

## Implementation notes

禁止辺に制限した零次微分に適用できるよう、二つの有限整数基底とその間の
線形写像を入力とする。単項イデアル整域上の一般の基底存在定理では、列基本変形と
各基底ベクトルの対応が得られない。そこで補題21.24 の整数 Smith 形から
得た行列の核の基底を、始域の座標同型で元の写像の核へ戻す。
基底の取り出しに使う選択に依存せず、各座標は列変形行列から計算できる。

座標同型を核に制限するときは部分加群の整数倍を使う。加法群から定まる整数倍でも
同じ同型を使えるよう、基底を移すときに `AddEquiv.toIntLinearEquiv` を通す。
-/

open Module
noncomputable section
namespace SHIGURE.Ariadne.Integral

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    {m n : ℕ} (a : Basis (Fin m) ℤ M) (b : Basis (Fin n) ℤ N) (f : M →ₗ[ℤ] N)

/-- 構成16.28 の `smithBasis` のための座標同定。有限整数基底 `a, b` による
行列表示は、整数線形写像 `f` の核を行列の整数核へ全単射で送る。 -/
theorem map_ker_toMatrix :
    (LinearMap.ker f).map a.equivFun.toLinearMap =
      LinearMap.ker (LinearMap.toMatrix a b f).mulVecLin := by
  apply Submodule.ext
  intro x
  obtain ⟨y, rfl⟩ := a.equivFun.surjective x
  rw [Submodule.mem_map_equiv, a.equivFun.symm_apply_apply, LinearMap.mem_ker,
    LinearMap.mem_ker, Matrix.mulVecLin_apply, a.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr, ← b.equivFun_apply, map_eq_zero_iff _ b.equivFun.injective]

/-- 構成16.28 の整数核基底。有限整数基底 `a, b` と整数線形写像 `f` から
`Smith.integerForm` で階数と基本変形を求め、`Smith.Form.kernel_basis` で基底を得る。 -/
def smithBasis :
    Basis (Fin (m - (Smith.integerForm (LinearMap.toMatrix a b f)).diag.rank)) ℤ
      (LinearMap.ker f) := by
  let e := by
    letI : Module ℤ (LinearMap.ker f) := (LinearMap.ker f).module
    exact (a.equivFun.ofSubmodules _ _ (map_ker_toMatrix a b f)).symm.toAddEquiv
  exact (Smith.integerForm (LinearMap.toMatrix a b f)).kernel_basis.choose.map e.toIntLinearEquiv

/-- 構成16.28 の `smithBasis` の座標公式。指定基底で表した `f` の Smith 形の
階数を `r` とすると、零始まりの第 `j` 基底ベクトルは列変形行列の第 `r + j` 列に対応する。 -/
theorem repr_smithBasis (i : Fin m)
    (j : Fin (m - (Smith.integerForm (LinearMap.toMatrix a b f)).diag.rank)) :
    a.repr (smithBasis a b f j).val i =
      (Smith.integerForm (LinearMap.toMatrix a b f)).change.right.val i
        (Smith.trailing (Smith.integerForm (LinearMap.toMatrix a b f)).diag.cols j) := by
  let B := (Smith.integerForm (LinearMap.toMatrix a b f)).kernel_basis.choose
  rw [← a.equivFun_apply, smithBasis, Basis.map_apply]
  change a.equivFun (a.equivFun.symm (B j).val) i = _
  rw [a.equivFun.apply_symm_apply]
  exact (Smith.integerForm (LinearMap.toMatrix a b f)).kernel_basis.choose_spec i j

end SHIGURE.Ariadne.Integral
