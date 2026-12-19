import Formal.SHIGURE.Part5.Arithmetic.Reflection
import Formal.SHIGURE.Part5.Diagnostics.ConeProduct

/-!
# 定理16.29　比較行列の核と写像錐の閉元

## Implementation notes

§16.2 の `Cone.prodEquiv` で座標を読み、成分の交換と符号反転を
`LinearEquiv.ofSubmodules` で二つの核へ制限する。対の複体を別に定義すると、
長完全列に使う `Cone.proj` との比較が別途必要になる。
次数の同定には `XIsoOfEq` を使い、定理16.29 の次数 `n` と
`classOf` が受け取る次数 `n - 1` の閉元をそのまま結ぶ。

指定比較と次数は定理16.29 の入力である。核の同定は有限自由性や整数基底を
使わず、定義16.1 の任意の可換環で成り立つ。
-/

open CategoryTheory CochainComplex

universe u v
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic

variable {R : Type v} [CommRing R] {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  (F : C ⟶ D) (n : ℤ)

/-- 定理16.29 の `coneEquiv` 用の補題。§16.2 の隣接次数の同定のもとで
錐の微分が消える条件を元の二つの等式に戻す。 -/
private theorem cone_closed_iff (m : ℤ) (h : m + 1 = n) (z : C.X n) (b : D.X m) :
    (Cone.prodEquiv F m).symm (b, -(C.XIsoOfEq h).inv z) ∈
        LinearMap.ker ((mappingCone F).d m (m+1)).hom ↔
      (C.d n (n+1)).hom z = 0 ∧ (F.f n).hom z = (D.d m n).hom b := by
  subst n
  rw [LinearMap.mem_ker, ← (Cone.prodEquiv F (m+1)).map_eq_zero_iff]
  change Cone.prodEquiv F (m+1) ((mappingCone F).d m (m+1)
    ((Cone.prodEquiv F m).symm (b, -z))) = 0 ↔ _
  rw [Cone.prodEquiv_d_symm, Prod.mk_eq_zero, map_neg, map_neg, neg_neg,
    ← sub_eq_add_neg, sub_eq_zero, and_comm]
  exact and_congr Iff.rfl eq_comm

/-- 定理16.29 の写像錐による解釈。指定比較の行列の核を、同じ比較の
§16.2 の錐の次数 `n - 1` の閉元に線形同型で移す。 -/
def coneEquiv : (block F n).ker ≃ₗ[R]
    LinearMap.ker ((mappingCone F).d (n-1) (n-1+1)).hom := by
  let e := (LinearEquiv.prodComm R (C.X n) (D.X (n-1))).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl R (D.X (n-1)))
      ((C.XIsoOfEq (sub_add_cancel n 1)).symm.toLinearEquiv.trans (LinearEquiv.neg R))).trans
        (Cone.prodEquiv F (n-1)).symm)
  refine e.ofSubmodules _ _ ?_
  apply Submodule.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_ker_block]
  exact (cone_closed_iff F n (n-1) (sub_add_cancel n 1) x.1 x.2).symm

/-- 定理16.29 の核の任意の対について、`coneEquiv` を §16.2 の座標で読むと
指定比較の原始元と閉元の負の対になる。 -/
theorem coneEquiv_apply (x : (block F n).ker) :
    Cone.prodEquiv F (n-1) (coneEquiv F n x).val =
      (x.val.2, -(C.XIsoOfEq (sub_add_cancel n 1)).inv x.val.1) :=
  LinearEquiv.apply_symm_apply _ _

/-- 定理16.29 の `coneEquiv` と §16.2 の射影の互換性。核の元に射影を適用し
次数を `n` に同定すると、第一成分の負が得られる。 -/
theorem proj_coneEquiv (x : (block F n).ker) :
    (C.XIsoOfEq (sub_add_cancel n 1)).hom ((Cone.proj F).f (n-1) (coneEquiv F n x).val) =
      -x.val.1 := by
  rw [Cone.proj_f_apply, coneEquiv_apply, map_neg, ← ModuleCat.comp_apply, Iso.inv_hom_id]
  rfl

end SHIGURE.IntegerRegulator.Reflection
