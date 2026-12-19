import Formal.SHIGURE.Part5.Arithmetic.ScalarTwo

/-!
# 例C.8　整数倍の二項複体のねじれ群

## Implementation notes

定義16.1 の閉元から類への全射と整数座標から剰余への全射の核を比較する。
位数だけの比較では整数代表の対応が残らないので、第一同型定理で類の像を指定する。
負の m にも同じ剰余環を使えるよう、法は絶対値とする。
ねじれ部分群では部分加群由来の整数作用と加法群由来の整数作用が定義上異なるため、
包含の加法同型を `AddEquiv.toIntLinearEquiv` で標準の整数作用に合わせる。
-/

noncomputable section
namespace SHIGURE.IntegerRegulator.Two
open SHIGURE.Diagnostic

variable (m : ℤ)

/-- 例C.8 の整数倍の複体で、任意の閉元をその唯一の座標の剰余に送る。 -/
def scalarResidue :
    LinearMap.ker ((complex (scalar m)).d 1 2).hom →ₗ[ℤ] ZMod m.natAbs :=
  (Int.castAddHom (ZMod m.natAbs)).toIntLinearMap.comp
    ((LinearMap.proj (0 : Fin 1)).comp
      (LinearMap.ker ((complex (scalar m)).d 1 2).hom).subtype)

/-- 例C.8 の `scalarResidue` の全射性。二項複体の次数 2 が零なので任意の整数が閉元を与える。 -/
theorem scalarResidue_surjective : Function.Surjective (scalarResidue m) := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  haveI := outside (scalar m) 2 (by decide)
  exact ⟨⟨fun _ => n, LinearMap.mem_ker.mpr (Subsingleton.elim _ _)⟩, rfl⟩

/-- 例C.8 の `scalarResidue` の核。指定された微分の像を `scalar_range` で判定する。 -/
theorem ker_classOf_scalar :
    LinearMap.ker (classOf (complex (scalar m)) 1) = LinearMap.ker (scalarResidue m) := by
  ext z
  rw [LinearMap.mem_ker, classOf_eq_zero_iff, LinearMap.mem_ker]
  change z.val ∈ LinearMap.range ((complex (scalar m)).d 0 1).hom ↔
    (((z.val : Fin 1 → ℤ) 0 : ℤ) : ZMod m.natAbs) = 0
  rw [Three.d_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
  exact scalar_range m _

/-- 例C.8 の整数 H¹ の剰余環表示。二つの全射の核が一致するので m の非零性は不要。 -/
def scalarClassEquiv : (complex (scalar m)).homology 1 ≃ₗ[ℤ] ZMod m.natAbs :=
  ((classOf (complex (scalar m)) 1).quotKerEquivOfSurjective
    (classOf_surjective _ _)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (ker_classOf_scalar m)).trans
        ((scalarResidue m).quotKerEquivOfSurjective (scalarResidue_surjective m)))

/-- 例C.8 の `scalarClassEquiv` の評価。任意の閉元の整数代表から剰余を計算する。 -/
theorem scalarClassEquiv_classOf (z : LinearMap.ker ((complex (scalar m)).d 1 2).hom) :
    scalarClassEquiv m (classOf (complex (scalar m)) 1 z) =
      (((z.val : Fin 1 → ℤ) 0 : ℤ) : ZMod m.natAbs) := by
  rw [scalarClassEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- 例C.8 で本文の非零整数 m が H¹ の全ての類を消すので、ねじれ部分群が全体に一致する。 -/
theorem torsion_scalar_eq_top (hm : m ≠ 0) :
    Submodule.torsion ℤ ((complex (scalar m)).homology 1) = ⊤ := by
  apply eq_top_iff.mpr
  intro t _
  refine ⟨⟨m, mem_nonZeroDivisors_iff_ne_zero.mpr hm⟩, ?_⟩
  refine (int_smul_eq_zsmul ((complex (scalar m)).homology 1).isModule m t).trans ?_
  apply (scalarClassEquiv m).injective
  rw [map_zsmul, map_zero, zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd m m.natAbs).mpr
    (Int.natAbs_dvd.mpr dvd_rfl), zero_mul]

/-- 例C.8 の T¹ と ℤ/mℤ の整数線形同型。本文の非零性を `torsion_scalar_eq_top` に使う。 -/
def scalarTorsionEquiv (hm : m ≠ 0) :
    Submodule.torsion ℤ ((complex (scalar m)).homology 1) ≃ₗ[ℤ] ZMod m.natAbs :=
  let e : Submodule.torsion ℤ ((complex (scalar m)).homology 1) ≃+
      (complex (scalar m)).homology 1 := by
    letI := (Submodule.torsion ℤ ((complex (scalar m)).homology 1)).module
    exact (LinearEquiv.ofTop _ (torsion_scalar_eq_top m hm)).toAddEquiv
  (e.trans (scalarClassEquiv m).toAddEquiv).toIntLinearEquiv

/-- 例C.8 の `scalarTorsionEquiv` の評価。本文の非零性の下で H¹ の同型をそのまま使う。 -/
theorem scalarTorsionEquiv_apply (hm : m ≠ 0)
    (x : Submodule.torsion ℤ ((complex (scalar m)).homology 1)) :
    scalarTorsionEquiv m hm x = scalarClassEquiv m x.val := rfl

/-- 例C.8 の整数倍の例で定理C.7 に代入する t₁。本文の m ≠ 0 から剰余環の有限性を得る。 -/
theorem torsionOrder_scalar (hm : m ≠ 0) :
    torsionOrder (complex (scalar m)) 1 = m.natAbs := by
  haveI : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.mpr hm⟩
  rw [torsionOrder, Nat.card_congr (scalarTorsionEquiv m hm).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card]

end SHIGURE.IntegerRegulator.Two
