import Formal.SHIGURE.Part5.Geometry.JumpBlocks
import Formal.SHIGURE.Part5.Geometry.JumpHomology

/-!
# 例16.11　二つの読み出しの一次コホモロジー

## Implementation notes

合流前後のいずれにも定義16.1 の入力から構成した同じ周期写像を使う。
係数が体という条件は次元の計算にのみ必要で、ここでは零環でも同型が成立する。
-/

open CategoryTheory
open SHIGURE.Diagnostic.Gluing
noncomputable section
universe u v r
namespace SHIGURE.Diagnostic.Jump

variable {W : Type v} [Zero W] (t : W) (Λ : Type r) [CommRing Λ]

/-- 例16.11 の増加例。非零点ではどのラベルも一周できない。 -/
theorem subsingleton_rise (ht : t ≠ 0) :
    Subsingleton ((diagram (rising t)).H Λ 1) :=
  subsingleton_of_not_full (ofInput (diagram (rising t))) Λ
    fun i hi => ht ((full_rising_iff t i).mp hi)

/-- 例16.11 の増加例。零点では一つの周期を取る。 -/
def riseZero (ht : t = 0) : (diagram (rising t)).H Λ 1 ≃ₗ[Λ] Λ :=
  (periodEquiv (ofInput (diagram (rising t))) Λ).trans
    ((LinearEquiv.funCongrLeft Λ Λ (riseZeroEquiv t ht)).trans
      (LinearEquiv.funUnique Unit Λ Λ))

/-- 例16.11 の減少例。零点では二つの Source が各辺で同じ値を取る。 -/
def fallZero (ht : t = 0) : (diagram (falling t)).H Λ 1 ≃ₗ[Λ] Λ :=
  (periodEquiv (ofInput (diagram (falling t))) Λ).trans
    ((LinearEquiv.funCongrLeft Λ Λ (fallZeroEquiv t ht)).trans
      (LinearEquiv.funUnique Unit Λ Λ))

/-- 例16.11 の減少例。非零点では定数と台帳係数の二つの周期を取る。 -/
def fallNonzero (ht : t ≠ 0) : (diagram (falling t)).H Λ 1 ≃ₗ[Λ] (Bool → Λ) :=
  (periodEquiv (ofInput (diagram (falling t))) Λ).trans
    (LinearEquiv.funCongrLeft Λ Λ (fallEquiv t ht))

/-- 例16.11 の減少例の合流前に読み出す各周期の座標。 -/
theorem fallNonzero_apply (ht : t ≠ 0) (x : (diagram (falling t)).H Λ 1) (c : Bool) :
    fallNonzero t Λ ht x c =
      periodEquiv (ofInput (diagram (falling t))) Λ x (fallEquiv t ht c) := rfl

end SHIGURE.Diagnostic.Jump
