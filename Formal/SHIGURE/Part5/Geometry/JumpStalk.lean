import Formal.SHIGURE.Part5.Geometry.JumpLedger
import Formal.SHIGURE.Part5.Geometry.JumpValues
import Formal.SHIGURE.Part5.Geometry.ScalarDimension

/-!
# 例16.11　台帳の診断の幾何点における値

## Implementation notes

操作の第二成分から得た係数で構成16.8 の複体を作り、定理16.9 の茎の同型を用いる。
体値点の座標は与えられたスキーム射から回収する。台帳の二つの配置を同じ基底で比較するため、
係数変更で支持や Source の数を変えない。
-/

open CategoryTheory AlgebraicGeometry CommRingCat Polynomial SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Jump
open RootFamily

variable {k Ω : Type} [CommRing k] [Field Ω] (Λ : Type)
  (x : Spec (.of Ω) ⟶ Spec (.of k[X]))

/-- 例16.11 の増加例で、幾何点ごとに操作の係数を読む。 -/
theorem eval_rising :
    Scalar.evalAt (rising (ledgerCoeff X)) (atPoint x) =
      rising (ULift.up (atPoint x X)) := by
  funext l s
  apply ULift.ext
  change atPoint x (rising (ledgerCoeff X) l s) = (rising (ULift.up.{1} (atPoint x X)) l s).down
  rw [rising_apply, rising_apply]
  split <;> first | exact ledgerCoeff_eval (atPoint x) | exact map_zero _

/-- 例16.11 の減少例で、幾何点ごとに操作の係数を読む。 -/
theorem eval_falling :
    Scalar.evalAt (falling (ledgerCoeff X)) (atPoint x) =
      falling (ULift.up (atPoint x X)) := by
  funext l s
  apply ULift.ext
  change atPoint x (falling (ledgerCoeff X) l s) = (falling (ULift.up.{1} (atPoint x X)) l s).down
  rw [falling_apply, falling_apply]
  split <;> first | exact ledgerCoeff_eval (atPoint x) | exact map_zero _

variable [IsAlgClosed Ω] [CommRing Λ]

/-- 例16.11 の増加例の実際の茎。台帳の操作から取り出した係数を辺 2 に置く。 -/
abbrev riseFiber :=
  scalarFiber (rising (ledgerCoeff X)) Λ (support Unit) (mono Unit) x

/-- 例16.11 の減少例の実際の茎。各辺の一方に台帳の操作の係数を置く。 -/
abbrev fallFiber :=
  scalarFiber (falling (ledgerCoeff X)) Λ (support Bool) (mono Bool) x

/-- 例16.11 の増加例の茎を評価後の三辺の複体に同定する。 -/
def riseFiberIso :
    riseFiber Λ x ≅ (diagram (rising (ULift.up.{1} (atPoint x X)))).complex Λ :=
  scalarFiberIso _ Λ (support Unit) (mono Unit) x ≪≫
    eqToIso (congrArg (fun a => (diagram a).complex Λ) (eval_rising x))

/-- 例16.11 の減少例の茎を評価後の六つの Source の複体に同定する。 -/
def fallFiberIso :
    fallFiber Λ x ≅ (diagram (falling (ULift.up.{1} (atPoint x X)))).complex Λ :=
  scalarFiberIso _ Λ (support Bool) (mono Bool) x ≪≫
    eqToIso (congrArg (fun a => (diagram a).complex Λ) (eval_falling x))

end SHIGURE.Diagnostic.Jump
