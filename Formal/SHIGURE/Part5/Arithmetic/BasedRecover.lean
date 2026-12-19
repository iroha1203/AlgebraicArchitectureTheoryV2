import Formal.SHIGURE.Part5.Arithmetic.BasedResidue

/-!
# 定理C.5　素数冪係数の複体上の合同解から整数修復を復元する

## Implementation notes

各素数冪で与えられた元を係数変更後の基底で座標化し、`recover` で中国剰余定理と
補題C.4 の補正を適用する。整数解の存在から一つを選ぶ方法では、与えられた合同解を
復元式に使えないので、入力と微分の等式を分け、元だけを復元関数に渡す。
素数冪の添字は `primePart_iff` による本文の条件の有限表示で、法が 1 なら空になる。
-/

open Matrix
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)
    (s : ∀ p : (modulus (differential C n a b)).primeFactors,
      (changeRing C (ZMod (primePart (modulus (differential C n a b)) p))).X (n-1))

/-- 定理C.5 の合同解の座標。付録 C.5 の隣接二項の有限整数基底から
微分行列と法を計算し、各素数冪への基底の拡大で座標を取る。 -/
def residueCoordinates : Residues (modulus (differential C n a b)) I :=
  fun p => (a.baseChange (ZMod (primePart (modulus (differential C n a b)) p))).equivFun (s p)

/-- 定理C.5 の `residueCoordinates` の API。各素数冪で整数コサイクルの像を
微分として与える元から、同じ素数冪での行列方程式の解を得る。 -/
theorem residueCoordinates_spec
    (hs : ∀ p, let R := ZMod (primePart (modulus (differential C n a b)) p)
      ((changeRing C R).d (n-1) n).hom (s p) = (extendCycle C n R z).val) :
    ∀ p, let R := ZMod (primePart (modulus (differential C n a b)) p)
      (differential C n a b).map (Int.castRingHom R) *ᵥ residueCoordinates C n a b s p =
        fun j => (b.equivFun z.val j : R) := by
  intro p R
  exact (changeRing_mulVec C n a b R (s p)).trans
    ((congrArg (b.baseChange R).equivFun (hs p)).trans (extendCycle_equivFun C n b R z))

/-- 定理C.5 の整数修復の構成。本文の整数コサイクルと各素数冪係数の元を
使い、補正後の座標を指定された整数基底で元の複体に戻す。 -/
def recoverCochain : C.X (n-1) :=
  a.equivFun.symm (recover (differential C n a b) (b.equivFun z.val)
    (residueCoordinates C n a b s))

/-- 定理C.5 の `recoverCochain` の計算式。付録 C.5 の指定基底での座標が
任意の合同データに対して中国剰余定理と多項式による復元式に一致する。 -/
theorem recoverCochain_equivFun :
    a.equivFun (recoverCochain C n a b z s) =
      recover (differential C n a b) (b.equivFun z.val) (residueCoordinates C n a b s) :=
  a.equivFun.apply_symm_apply _

/-- 定理C.5 の復元の正しさ。付録 C.5 の有限整数基底と整数コサイクルに対し、
実係数の類の消滅と各素数冪での合同解の式から、元の整数複体上の微分を計算する。
実係数の条件は補題C.4 の実微分像条件を `classOf_eq_zero_iff` で表したもの。 -/
theorem recoverCochain_spec
    (h : classOf (changeRing C ℝ) n (extendCycle C n ℝ z) = 0)
    (hs : ∀ p, let R := ZMod (primePart (modulus (differential C n a b)) p)
      ((changeRing C R).d (n-1) n).hom (s p) = (extendCycle C n R z).val) :
    (C.d (n-1) n).hom (recoverCochain C n a b z s) = z.val := by
  apply b.equivFun.injective
  rw [← differential_mulVec C n a b, recoverCochain_equivFun]
  exact recover_spec _ _ _ ((extendCycle_zero_iff C n a b ℝ z).mp h)
    (residueCoordinates_spec C n a b z s hs)

end SHIGURE.IntegerRegulator
